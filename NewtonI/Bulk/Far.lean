import NewtonI.Bulk.Impulse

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

lemma far_gap (h : R.omitSet i B) (hj : j ∈ R.farSet i B u t r)
    (hp : p ∈ Icc u t) :
    10 * (R.testPair i j x.pos).d p < R.gap i j p := by
  have hn := (R.far_mem h hj).2
  exact lt_of_not_ge fun hh => hn
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,hh⟩)
lemma far_pos (h : R.omitSet i B) (hj : j ∈ R.farSet i B u t r)
    (hp : p ∈ Icc u t) : 10*r ≤ R.gap i j p :=
  le_trans (mul_le_mul_of_nonneg_left ((R.testPair i j x.pos).rad p) (by norm_num))
    (x.far_gap h hj hp).le
lemma keep (h : R.omitSet i B) (hj : j ∈ R.farSet i B u t r) :
    (R.testPair i j x.pos).keep (Icc u t) = Icc u t := by
  apply Set.inter_eq_self_of_subset_left
  intro p hp
  change (R.testPair i j x.pos).d p ≤ R.gap i j p
  have hh := (R.testPair i j x.pos).rad p
  linarith [x.far_gap h hj hp,x.pos]

lemma same_gap (h : R.omitSet i B) (hj : j ∈ R.farSet i B u t r)
    (hp : p ∈ Icc u t) : R.gap i j p/2 ≤ R.P.r i j p ∧ R.P.r i j p ≤ 2*R.gap i j p :=
  R.compare x.ctrl (R.far_mem h hj).1 (x.sub hp) (x.rho hp) (x.far_pos h hj hp)

lemma meas_eq (h : R.omitSet i B) (hj : j ∈ R.farSet i B u t r) (ν : ℕ) :
    R.measAt i j u t r ν = ∫ p in Icc u t, R.N⁻¹ * (R.gap i j p^ν)⁻¹ := by
  change R.N⁻¹*(∫ p in (R.testPair i j x.pos).keep (Icc u t), (R.gap i j p^ν)⁻¹) = _
  rw [x.keep h hj,integral_const_mul]

lemma meas_int (h : R.omitSet i B) (hj : j ∈ R.farSet i B u t r) (ν : ℕ) :
    IntegrableOn (fun p => R.N⁻¹ * (R.gap i j p^ν)⁻¹) (Icc u t) volume := by
  have hi := (R.testPair i j x.pos).int_keep x.sub ν
  rw [x.keep h hj] at hi
  exact hi.const_mul _

lemma pair_abs (h : R.omitSet i B) (hj : j ∈ R.farSet i B u t r) :
    R.massAt i j u t ≤ 4*R.measAt i j u t r 2 ∧
    R.measAt i j u t r 3 ≤ 8 * (∫ p in Icc u t, R.cube i j p) := by
  have he := (R.far_mem h hj).1
  have ht := fun (p : ℝ) (hp : p ∈ Icc u t) =>
    R.gap_cost he (x.sub hp) (x.same_gap h hj hp)
  constructor
  · rw [x.meas_eq h hj,← integral_const_mul]
    exact setIntegral_mono_on ((R.P.cforce i j).norm.integrableOn_Icc.mono_set x.sub)
      ((x.meas_int h hj 2).const_mul _) measurableSet_Icc (fun p hp => (ht p hp).1)
  · rw [x.meas_eq h hj,← integral_const_mul]
    have hc : IntegrableOn (R.cube i j) (Icc u t) volume :=
      (R.P.pulse he.1).cD.integrableOn_Icc.mono_set x.sub
    exact setIntegral_mono_on (x.meas_int h hj 3) (hc.const_mul _) measurableSet_Icc
      (fun p hp => (ht p hp).2)


end
end NewtonI.Physical.Trial.Slice
