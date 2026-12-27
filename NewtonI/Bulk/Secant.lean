import NewtonI.Bulk.Difference
import NewtonI.Bulk.Absorb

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

lemma third_sum (T : Finset (Fin A.n)) :
    ∑ j ∈ T, R.measAt i j u t r 3 ≤ C*R.logN*R.step :=
  (meas_sum T 3).trans x.third

lemma far_error (h : R.omitSet i B) :
    ‖∑ j ∈ R.farSet i B u t r, R.offset i j u t r‖ ≤
      (12*C+96)*band A.n r := by
  let T := R.farSet i B u t r
  have ho := fun (j : Fin A.n) (hj : j ∈ T) => (R.far_mem h hj).1
  have he := offS_secant_sum_bound T (fun j => ‖R.offset i j u t r‖)
    (fun j => R.measAt i j u t r 3)
    (fun j => ∫ p in Icc u t, R.cube i j p) R.largeShift (R.w i) R.topW
    (A₀:=1) (Cshift:=R.ampShift) (N:=R.N) (β:=R.q.β) (K0:=12*r) (K1:=12)
    (fun j hj => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact x.difference h hj)
    (x.third_sum T) (fun j hj => (x.pair_abs h hj).2)
    (fun j hj => by rw [one_mul]; exact R.cube_budget (ho j hj).1 x.sub)
    (fun j _ => R.large_eq j)
    (R.path_sum (R.arm_rows x.ctrl) ho)
    (mul_nonneg (by norm_num) x.pos.le) (by norm_num) R.ampShift_nn
    zero_le_one R.log_pos.le R.nn (fun _ _ => R.wn _ _)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at he
  apply (norm_sum_le _ _).trans
  apply he.trans
  have hl : 0 ≤ 12*r*(C*R.logN) :=
    mul_nonneg (mul_nonneg (by norm_num) x.pos.le) (mul_nonneg x.c R.log_pos.le)
  have hh := mul_le_mul_of_nonneg_left (R.step_root x.ctrl) hl
  change 12*r*(C*R.logN)*R.step ≤ 12*r*(C*R.logN)*Real.sqrt R.step at hh
  rw [mul_assoc (12*r) (C*R.logN)] at hh
  apply (add_le_add hh (mul_le_mul_of_nonneg_left x.absorption
    (by norm_num : (0:ℝ) ≤ 12))).trans_eq
  unfold band logN step
  ring

omit x in
lemma cut_sum {ι E : Type*} [DecidableEq ι] [AddCommMonoid E] (S T : Finset ι) (f : ι → E) :
    ∑ j ∈ S, f j = (∑ j ∈ S \ T, f j) + ∑ j ∈ S ∩ T, f j := by
  have h : S \ T = S \ (S ∩ T) := by ext; simp
  rw [h,Finset.sum_sdiff Finset.inter_subset_left]

lemma weak_sum (h : R.omitSet i B) :
    ∑ j ∈ live i B, R.massAt i j u t ≤
      (4*C + costTrue R.q.K A.H A.M G C) * R.step := by
  rw [cut_sum (live i B) (R.reject i B u t r),R.split_live,add_mul,mul_assoc]
  apply add_le_add (x.far_mass h)
  apply le_trans _ ((x.true_cost h).trans (mul_le_mul_of_nonneg_left x.band_step (costTrue_nn _ _ _ _ _)))
  exact Finset.sum_le_sum fun j _ => R.mass_sub i j x.sub


end
end NewtonI.Physical.Trial.Slice
