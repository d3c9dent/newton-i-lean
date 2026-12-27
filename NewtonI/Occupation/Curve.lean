import NewtonI.Occupation.Centers
import NewtonI.Energy.Characteristics

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Occupation
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500

/-! This class is shared by individual labels on possibly different
regular prefixes and by exact characteristics. The centres are fixed
independently of the speed threshold U. -/
structure Curve (A : Cover.Family) (U₀ : ℝ) (K : ℕ) where
  s : ℝ
  x : ℝ → R3
  v : ℝ → R3
  centers : Finset ℝ
  origin : 0 ≤ s
  time : s ≤ A.T
  positive : 0 < U₀
  count : centers.card ≤ K
  dx : ∀ t ∈ Icc 0 s, HasDerivWithinAt x (v t) (Icc 0 s) t
  cv : ContinuousOn v (Icc 0 s)
  osc : ∀ U, U₀ ≤ U → ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 s,
    (∀ r ∈ centers, ∀ z ∈ uIcc t u, window A.n U K ≤ |z-r|) →
    ‖(v u-(∫ z in (0:ℝ)..u, A.D.B.E z (x z))) -
      (v t-(∫ z in (0:ℝ)..t, A.D.B.E z (x z)))‖ ≤ U/2000

variable {A : Cover.Family} {U₀ U t u : ℝ} {K : ℕ}
def particle (R : Trial A) (s : R.Stopped) (l : R.light) (i : Fin A.n) :
    Curve A R.Umin R.q.K where
  s := R.P.s
  x := R.P.X i
  v := R.P.V i
  centers := R.centers i
  origin := R.P.origin
  time := R.P.duration
  positive := R.U_pos
  count := R.centers_card s i
  dx := fun _ ht => (R.P.regular.dx ht i).hasDerivWithinAt
  cv := R.P.cV i
  osc := fun _ h _ ht _ hu ha => R.deviation_oscillation s l h ht hu ha

def characteristic (A : Cover.Family) (h : 0 < U₀) (K : ℕ) (z : PhasePoint) : Curve A U₀ K where
  s := A.T
  x t := (A.D.B.Φ t z).1
  v t := (A.D.B.Φ t z).2
  centers := ∅
  origin := A.D.B.hT.le
  time := le_rfl
  positive := h
  count := by simp
  dx := fun _ ht => A.D.B.pos_deriv ht z
  cv := A.D.B.hΦ_cont_vel z
  osc := by
    intro U hU t ht u hu _
    rw [← A.D.B.hΦ_ode_vel u hu z,← A.D.B.hΦ_ode_vel t ht z,sub_sub_cancel,sub_sub_cancel,
      sub_self,norm_zero]
    exact div_nonneg (h.trans_le hU).le (by norm_num)

namespace Curve
variable (X Y : Curve A U₀ K)

abbrev J := Icc 0 X.s
abbrev dom := Icc 0 (min X.s Y.s)
abbrev y (v : ℝ) := X.x v-Y.x v
abbrev w (v : ℝ) := X.v v-Y.v v
abbrev cuts := X.centers ∪ Y.centers
def away (U t : ℝ) := ∀ r ∈ X.cuts Y, window A.n U K ≤ |t-r|
abbrev E (t : ℝ) := A.D.B.E t (X.x t)
abbrev dev (t : ℝ) := X.v t - (∫ v in (0:ℝ)..t, X.E v)
lemma zero : (0:ℝ) ∈ X.J := ⟨le_rfl,X.origin⟩
lemma full (ht : t ∈ X.J) : t ∈ A.I := ⟨ht.1,ht.2.trans X.time⟩
lemma left : X.dom Y ⊆ X.J := Icc_subset_Icc_right (min_le_left _ _)
lemma right : X.dom Y ⊆ Y.J := Icc_subset_Icc_right (min_le_right _ _)
lemma card : (X.cuts Y).card ≤ 2*K := (Finset.card_union_le _ _).trans
  (by rw [two_mul]; exact Nat.add_le_add X.count Y.count)
lemma duration (ht : t ∈ X.dom Y) (hu : u ∈ X.dom Y) : |u-t| ≤ A.T := by
  have ht' := X.full (X.left Y ht)
  have hu' := X.full (X.left Y hu)
  exact abs_le.mpr ⟨by linarith [ht'.2,hu'.1],by linarith [ht'.1,hu'.2]⟩

lemma cx : ContinuousOn X.x X.J := fun _ ht => (X.dx _ ht).continuousWithinAt
lemma cE : ContinuousOn X.E X.J :=
  A.D.B.hE_cont.comp (continuousOn_id.prodMk X.cx) (fun _ h => ⟨X.full h,trivial⟩)
lemma int (ht : t ∈ X.J) (hu : u ∈ X.J) : IntervalIntegrable X.E volume t u :=
  (X.cE.mono (uIcc_subset_Icc ht hu)).intervalIntegrable
lemma dy (ht : t ∈ X.dom Y) : HasDerivWithinAt (X.y Y) (X.w Y t) (X.dom Y) t :=
  ((X.dx _ (X.left Y ht)).mono (X.left Y)).sub ((Y.dx _ (X.right Y ht)).mono (X.right Y))
lemma cw : ContinuousOn (X.w Y) (X.dom Y) := (X.cv.mono (X.left Y)).sub (Y.cv.mono (X.right Y))

lemma difference (ht : t ∈ X.J) (hu : u ∈ X.J) :
    X.v u - X.v t = X.dev u - X.dev t + (∫ v in t..u, X.E v) := by
  rw [dev,dev,← intervalIntegral.integral_interval_sub_left (X.int X.zero hu) (X.int X.zero ht)]
  abel
end Curve

end
end NewtonI.Occupation
