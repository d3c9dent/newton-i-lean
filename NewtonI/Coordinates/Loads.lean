import NewtonI.Coordinates.Two
import NewtonI.Pins.Matched

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open NewtonI.Moment
open Physical.Trial Physical.Prefix
variable {l h s : ℝ} {bg : Background} {e : Edge A.n}

def load (P : Trial A) (e : Edge A.n) (o : l ≤ h) (sub : Icc l h ⊆ P.P.J) : Load l h where
  c := P.G.τ e
  f t := 8 * (P.G.path e).D t
  order := o
  integrable := (continuousOn_const.mul ((P.G.path e).cD.mono sub)).intervalIntegrable_of_Icc o
  nn t ht := mul_nonneg (by norm_num) ((P.G.path e).D_nn (sub ht))

lemma load_eq (P : Trial A) (e : Edge A.n) (o : l ≤ h) (sub : Icc l h ⊆ P.P.J) (u : ℝ) :
    (load P e o sub).M u = 8 * (∫ t in Icc l h, |t-u| * (P.G.path e).D t) := by
  unfold Load.M
  rw [intervalIntegral.integral_of_le o,← integral_Icc_eq_integral_Ioc,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc (fun t _ => mul_left_comm _ (8:ℝ) _)

def jointExponent (c : ℕ) := 3*c+4
def loadExponent (c : ℕ) := 2*jointExponent c + 1 + 120000000*(c+1)
def loadPrice (bg : Background) (b : ℝ) := b ^ loadExponent (centrePow bg)

lemma load_price {b x y u v : ℝ} {c : ℕ} (hb : 3456002 ≤ b)
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (hx : x ≤ b ^ jointExponent c) (hy : y ≤ b ^ jointExponent c)
    (hu : u ≤ 8 * (3456002 * (1 + (c:ℝ) * Real.log b)))
    (hv : v ≤ 8 * (3456002 * (1 + (c:ℝ) * Real.log b))) :
    3 * ((1+x)*(1+y)) * Real.exp (2*(2+u+v)) ≤ b ^ loadExponent c := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hl : 1 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le hb0]
    linarith [Real.exp_one_lt_d9]
  have hp := one_le_pow₀ hb1 (n:=jointExponent c)
  have a : 3 * ((1+x)*(1+y)) ≤ b ^ (2*jointExponent c+1) := by
    have t := mul_le_mul (add_le_add hp hx) (add_le_add hp hy) (by positivity) (by positivity)
    rw [pow_succ,mul_comm 2 (jointExponent c),pow_mul]
    linarith only [t,mul_le_mul_of_nonneg_left (show (12:ℝ) ≤ b by linarith)
      (sq_nonneg (b ^ jointExponent c))]
  rw [loadExponent,pow_add]
  refine mul_le_mul a ?_ (Real.exp_pos _).le (by positivity)
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,Real.log_pow]
  push_cast
  linarith only [hu,hv,hl,show 0 ≤ (c:ℝ)*Real.log b from mul_nonneg (by positivity) (by linarith)]

lemma load_anchor (P : Trial A) (o : l ≤ h) (sub : Icc l h ⊆ P.P.J)
    (hm : profilePower A = bg.p) (hb : 3456002 ≤ A.b)
    (p : P.Stopped) (hp : P.passing e) (hc : |s-P.G.τ e| ≤ A.b^centrePow bg * P.G.h e) :
    (load P e o sub).M s ≤ A.b ^ jointExponent (centrePow bg) := by
  rw [load_eq]
  have a := P.pin_mass_one bg hm hb p hp hc le_rfl
  have b : (∫ t in Icc l h, |t-s| * (P.G.path e).D t) ≤
      ∫ t in P.P.J, |t-s| * (P.G.path e).D t :=
    setIntegral_mono_set (((continuousOn_id.sub (continuousOn_const (c:=s))).abs.mul
      (P.G.path e).cD).integrableOn_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
        mul_nonneg (abs_nonneg _) ((P.G.path e).D_nn ht)) (Eventually.of_forall sub)
  exact (mul_le_mul_of_nonneg_left (b.trans a) (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by
    unfold jointExponent; ring)

lemma load_centre (P : Trial A) (o : l ≤ h) (sub : Icc l h ⊆ P.P.J)
    (hm : profilePower A = bg.p) (hb : 3456002 ≤ A.b)
    (p : P.Stopped) (hp : P.passing e) :
    (load P e o sub).M (load P e o sub).c ≤
      8 * (3456002 * (1 + (centrePow bg:ℝ)*Real.log A.b)) := by
  have hb1 : 1 ≤ A.b := by linarith
  have hθ := ((P.sizes p).profiles e hp.1).depth.trans (P.pin_K_bound hm (by linarith))
  have hl : P.logPlus e ≤ (centrePow bg : ℝ)*Real.log A.b := by
    apply _root_.max_le (mul_nonneg (by positivity) (Real.log_nonneg hb1))
    rw [← Real.log_pow]
    exact Real.log_le_log (P.G.θ_pos e) hθ
  rw [load_eq]
  exact mul_le_mul_of_nonneg_left ((P.firstD_bound p hp sub).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) (by norm_num))) (by norm_num)

theorem loads_of_passages (hm : profilePower A = bg.p) (hb : 3456002 ≤ A.b)
    (p : P.Stopped) (q : Q.Stopped) (hp : P.passing e) (hq : Q.passing e)
    (hc : |s-P.G.τ e| ≤ A.b^centrePow bg * P.G.h e)
    (hd : |s-Q.G.τ e| ≤ A.b^centrePow bg * Q.G.h e) :
    TwoLoads (P.kernel Q e e) (P.commonTime Q) s (loadPrice bg A.b) := by
  intro l h o sub
  have a := sub.trans (P.common_left Q)
  have b := sub.trans (P.common_right Q)
  refine ⟨load P e o a,load Q e o b,?_,load_price hb ((load P e o a).M_nn s)
    ((load Q e o b).M_nn s) (load_anchor P o a hm hb p hp hc) (load_anchor Q o b hm hb q hq hd)
    (load_centre P o a hm hb p hp) (load_centre Q o b hm hb q hq)⟩
  intro t ht
  change 2 * P.kernel Q e e t ≤ 8 * (P.G.path e).D t + 8 * (Q.G.path e).D t
  linarith only [P.kernel_le_self (e:=e) Q (a ht) (b ht)]
end
end NewtonI.Coordinates
