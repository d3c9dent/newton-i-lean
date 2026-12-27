import NewtonI.Bulk.Sum

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial.Slice
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Occupation Bulk
open scoped Classical
set_option maxRecDepth 3600
variable {A : Cover.Family} {R : Trial A} {G C D u t r p : ℝ} {i j : Fin A.n}
    {B T : Finset (Fin A.n)}
    (x : R.Slice G C D i u t r)
include x

lemma pos : 0 < r := (R.rho_pos t).trans_le x.lower
lemma sub : Icc u t ⊆ R.P.J := Icc_subset_Icc x.left.1 x.time.2
lemma rho (hp : p ∈ Icc u t) : R.rho p ≤ r :=
  (bulkRho_le_of_le R.two hp.2).trans x.lower
lemma band_nn : 0 ≤ band A.n r :=
  mul_nonneg (mul_pos x.pos R.log_pos).le (Real.sqrt_nonneg _)
lemma band_step : band A.n r ≤ R.step :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x.listed.2 R.log_pos.le)
    (Real.sqrt_nonneg _)).trans x.ctrl.size.upper
lemma single_bound (j : Fin A.n) : ‖R.sampleF i j r (Icc u t)‖ ≤ D*R.logN/r := by
  let P := R.testPair i j x.pos
  have he : ‖P.F (Icc u t)‖ ≤ P.H (Icc 0 t) 2 := by
    have eq : (fun v => ‖P.K v‖) = P.B 2 := funext fun _ => norm_gravity _
    apply (norm_integral_le_integral_norm _).trans
    rw [eq]
    apply setIntegral_mono_set (P.int_wide (Icc_subset_Icc_right x.time.2) 2)
      (Eventually.of_forall (P.nn 2))
    exact Eventually.of_forall (fun _ h => P.widen ⟨⟨x.left.1.trans h.1.1,h.1.2⟩,h.2⟩)
  exact he.trans (x.single j).1

lemma sample_cost (h : R.omitSet i B) :
    ‖R.N⁻¹ • ∑ j ∈ R.reject i B u t r, R.sampleF i j r (Icc u t)‖ ≤
      (C+1)*D*band A.n r := by
  rw [Finset.smul_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ ∈ R.reject i B u t r, R.N⁻¹*(D*R.logN/r))
  · apply Finset.sum_le_sum
    intro j _
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr R.nn).le]
    exact mul_le_mul_of_nonneg_left (x.single_bound j) (inv_pos.mpr R.nn).le
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact Bulk.single_le R.P.nn R.log_pos.le R.step_pos.le (R.step_root x.ctrl)
      x.pos x.d x.c (R.reject_count x h)

lemma true_cost (h : R.omitSet i B) :
    ∑ j ∈ R.nearSet i B u t r, R.P.I i j ≤
      costTrue R.q.K A.H A.M G C * band A.n r := by
  let E := R.nearSet i B u t r
  have ee : E ⊆ live i B := Finset.inter_subset_left
  have hc : (E.card:ℝ) ≤ (C+1)*span A.n r^2 :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans (R.reject_count x h)
  have hl := R.log_pos
  have hh : 0 ≤ (∑ j ∈ E, min 1 (R.w i j)) :=
    Finset.sum_nonneg fun _ _ => le_min zero_le_one (R.wn _ _)
  have hb : i ∉ E := fun h => live_skip _ _ (ee h)
  have hd := sum_trace_bound E (R.w i) (R.P.I i) (β:=R.q.β) zero_le_one hl.le R.nn R.IC_nn
    (fun j _ => R.wn i j) (fun _ hj => R.live_small h (ee hj))
    (fun j hj => by
      rw [one_mul]
      exact R.ordinary_I x.ctrl.s x.ctrl.trace (live_mem (ee hj)).1 (R.live_small h (ee hj)))
  rw [one_mul] at hd
  apply hd.trans
  rw [← span_band R.P.nn]
  exact Bulk.sum_le R.nn (R.log_one x.ctrl) R.IC_nn
    (zero_le_one.trans (R.span_one x.ctrl x.listed.1)) hh (rowCost_pos G).le x.c
    (Nat.cast_nonneg _) (Real.rpow_pos_of_pos R.nn _).le hc
    (R.clipped_sum (R.arm_rows x.ctrl) hb) (R.span_low x.ctrl x.listed.1)


end
end NewtonI.Physical.Trial.Slice
