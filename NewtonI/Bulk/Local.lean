import NewtonI.Bulk.Remainder

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

open Bulk

def shortCost (K : ℕ) (H M G C D : ℝ) :=
  costTrue K H M G C + (12*C+96) + C + (C+1)*D
def shortMass (K : ℕ) (H M G C : ℝ) :=
  4*C+costTrue K H M G C

abbrev budget (G C D : ℝ) := shortCost R.q.K A.H A.M G C D
abbrev absoluteCost (G C : ℝ) := shortMass R.q.K A.H A.M G C

lemma budget_nn (G : ℝ) (hc : 0 ≤ C) (hd : 0 ≤ D) : 0 ≤ R.budget G C D := by
  have := costTrue_nn R.q.K A.H A.M G C
  unfold budget shortCost
  positivity
lemma absolute_nn (G : ℝ) (hc : 0 ≤ C) : 0 ≤ R.absoluteCost G C :=
  add_nonneg (by positivity) (costTrue_nn _ _ _ _ _)

namespace Slice
variable {R} {B : Finset (Fin A.n)} (x : R.Slice G C D i u t r)
include x

lemma near_error (h : R.omitSet i B) :
    ‖∑ j ∈ R.nearSet i B u t r, R.kick i j u t‖ ≤
      costTrue R.q.K A.H A.M G C*band A.n r := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (x.true_cost h)
  exact Finset.sum_le_sum fun _ _ => (R.kick_norm _ _ _ _).trans (R.mass_sub _ _ x.sub)

lemma interval_error (h : R.omitSet i B) :
    ‖R.remainder i B t - R.remainder i B u‖ ≤ R.budget G C D*band A.n r := by
  have hs : C*r*R.logN*R.step ≤ C*band A.n r := by
    apply (mul_le_mul_of_nonneg_left (R.step_root x.ctrl)
      (mul_nonneg (mul_nonneg x.c x.pos.le) R.log_pos.le)).trans_eq
    rw [band,mul_assoc C,mul_assoc C]
  rw [R.rem_split i B x.time x.left r,add_sub_assoc]
  apply (norm_sub_le _ _).trans
  rw [budget,shortCost,add_mul,add_mul,add_mul]
  apply add_le_add _ (x.sample_cost h)
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_add_le _ _).trans (add_le_add (x.near_error h) (x.far_error h)))
    (x.signed.trans hs)

lemma step_error (h : R.omitSet i B) :
    |‖R.remainder i B t‖ - ‖R.remainder i B u‖| ≤
      2*R.budget G C D*R.logN*Real.sqrt R.step*R.rho t := by
  apply (abs_norm_sub_norm_le _ _).trans
  apply (x.interval_error h).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right x.upper R.log_pos.le) (Real.sqrt_nonneg _))
    (R.budget_nn G x.c x.d)).trans_eq
  ring

end Slice


end
end NewtonI.Physical.Trial
