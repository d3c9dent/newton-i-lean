import NewtonI.Slow.Binary
import NewtonI.Parameters.Simultaneous

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q M a b c K B d : ℝ}

open Particles Physical Physical.Trial Physical.Prefix
open scoped Interval
variable {A : Cover.Family} {R S : Trial A} {bg : Background} {e : Edge A.n}
  {s t u v Z Y : ℝ} {i j : Fin A.n}
open Binary Linear

def basePower (bg : Background) := 1 + max (slowPower (centrePow bg))
  (responsePower bg.T bg.H (2*bg.H+2))
def responseExponent (bg : Background) := basePower bg + (widthPower bg.p + 1)
def charge (bg : Background) (A : Cover.Family) :=
  20000000000 ≤ A.b ∧ A.H ≤ Real.log A.b ∧ A.R ≤ A.b ∧ Matches bg A A.n
def aligned (R S : Trial A) (e : Edge A.n) : Prop :=
  R.passing e ∧ S.passing e ∨ R.SameCell S e

lemma first (h : charge bg A) (hv : 0 ≤ v) (D : Data R S e s t v Y Z)
    (a : aligned R S e) :
    phase R S e t ≤ A.b^basePower bg*R.N^(3*v)*bill R S e s v Y Z := by
  have T := h.2.2.2.2.1
  have H := h.2.2.2.2.2.1
  have hq := Real.one_le_rpow R.one (show 0 ≤ 3*v by positivity)
  have hb := A.bp
  rcases a with ⟨hp,hq'⟩|a
  · have hm : profilePower A = bg.p := by rw [profilePower,T,H]; rfl
    exact (passages hm h.1 h.2.1 hv D.p D.q hp hq' D.first D.last D.input
      (fun _ hu => source_bound R S e (D.domain hu))).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ A.b1
          (show slowPower (centrePow bg) ≤ basePower bg by unfold basePower; omega))
          (zero_le_one.trans hq)) D.positive)
  have he : binaryPower A = responsePower bg.T bg.H (2*bg.H+2) := by rw [binaryPower,T,H]
  refine (binary D a).trans (mul_le_mul_of_nonneg_right
    (le_trans ?_ (le_mul_of_one_le_right (pow_nonneg hb.le (basePower bg)) hq)) D.positive)
  rw [basePower,pow_add,pow_one,he]
  exact mul_le_mul (by linarith [h.1]) (pow_le_pow_right₀ A.b1 (le_max_right _ _))
    (by positivity) hb.le

lemma enclose {r s : ℕ} {X W E F : ℝ} (hb : 1 ≤ b) (hq : 0 ≤ q)
    (h : X ≤ b^r*q*(W+E)) (hw : 0 ≤ W) (he : E ≤ b^s*F) :
    X ≤ b^(r+s)*q*(W+F) := by
  rw [pow_add, mul_right_comm (b^r), mul_assoc (b^r*q)]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hq)
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left hw (one_le_pow₀ hb)) he

/-- Lemma l:slowtransfer on any segment of the common prefix.
The primitive bound Z is for the increment from the anchor. -/
theorem l_slowtransfer (h : charge bg A) (hv : 0 ≤ v) (D : Data R S e s t v Y Z)
    (a : aligned R S e) :
    phase R S e t ≤ A.b^responseExponent bg*R.N^(3*v)*
      (phase R S e s + Z + scale R.N v*Y) := by
  have T := h.2.2.2.2.1
  have H := h.2.2.2.2.2.1
  have hm : profilePower A = bg.p := by rw [profilePower,T,H]; rfl
  have hb := A.bp
  have hy := (norm_nonneg _).trans (D.positions _ left_mem_uIcc)
  have hk : 0 ≤ scale R.N v := Real.rpow_nonneg R.nn.le _
  have hn : 0 ≤ phase R S e s := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hx : diffCost R v Y ≤ A.b^(widthPower bg.p+1)*(scale R.N v*Y) := by
    unfold diffCost
    rw [hm,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right h.2.2.1
      (show 0 ≤ A.b^widthPower bg.p*(scale R.N v*Y) by positivity)]
  exact enclose (r:=basePower bg) (s:=widthPower bg.p+1) A.b1 (Real.rpow_nonneg R.nn.le _)
    (first h hv D a) (add_nonneg hn D.nn) hx

end
end NewtonI.Slow

