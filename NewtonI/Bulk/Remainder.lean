import NewtonI.Bulk.Secant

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
variable {B : Finset (Fin A.n)}

def residual (i : Fin A.n) (B : Finset (Fin A.n)) (v : ℝ) :=
  (∑ j ∈ live i B, R.P.force i j v) - R.P.E i v
def remainder (i : Fin A.n) (B : Finset (Fin A.n)) (t : ℝ) :=
  ∫ v in (0:ℝ)..t, R.residual i B v

lemma residual_cont (i : Fin A.n) (B : Finset (Fin A.n)) : ContinuousOn (R.residual i B) R.P.J :=
  (continuousOn_finsetSum _ (fun j _ => R.P.cforce i j)).sub (R.P.cE i)
lemma remainder_zero (i : Fin A.n) (B : Finset (Fin A.n)) : R.remainder i B 0 = 0 :=
  intervalIntegral.integral_same
lemma rem_inc (i : Fin A.n) (B : Finset (Fin A.n)) (ht : t ∈ R.P.J) (hu : u ∈ Icc 0 t) :
    R.remainder i B t - R.remainder i B u =
      (∑ j ∈ live i B, R.kick i j u t) - ∫ v in Icc u t, R.P.E i v := by
  have hu' : u ∈ R.P.J := Icc_subset_Icc_right ht.2 hu
  have he := R.residual_cont i B
  have hsub : Icc u t ⊆ R.P.J := Icc_subset_Icc hu.1 ht.2
  have hi : ∀ j ∈ live i B, IntegrableOn (R.P.force i j) (Icc u t) volume :=
    fun j _ => (R.P.cforce i j).integrableOn_Icc.mono_set hsub
  have ha : IntegrableOn (fun v => ∑ j ∈ live i B, R.P.force i j v) (Icc u t) volume :=
    (continuousOn_finsetSum _ (fun j _ => R.P.cforce i j)).integrableOn_Icc.mono_set hsub
  rw [remainder,remainder,← intervalIntegral.integral_add_adjacent_intervals
    (he.mono (R.sub_I hu')).intervalIntegrable
    (he.mono (uIcc_subset_Icc hu' ht)).intervalIntegrable,add_sub_cancel_left,
    intervalIntegral.integral_of_le hu.2,← integral_Icc_eq_integral_Ioc]
  unfold residual
  rw [integral_sub ha ((R.P.cE i).integrableOn_Icc.mono_set hsub),
    integral_finsetSum (f:=fun j => R.P.force i j) _ hi]

lemma rem_split (i : Fin A.n) (B : Finset (Fin A.n)) (ht : t ∈ R.P.J) (hu : u ∈ Icc 0 t)
    (r : ℝ) :
    R.remainder i B t - R.remainder i B u =
      (∑ j ∈ R.nearSet i B u t r, R.kick i j u t) +
      (∑ j ∈ R.farSet i B u t r, R.offset i j u t r) +
      (R.N⁻¹ • ∑ j, R.sampleF i j r (Icc u t)) - (∫ v in Icc u t, R.P.E i v) -
      R.N⁻¹ • ∑ j ∈ R.reject i B u t r, R.sampleF i j r (Icc u t) := by
  rw [R.rem_inc i B ht hu,Slice.cut_sum (live i B) (R.reject i B u t r),R.split_live]
  unfold offset
  rw [Finset.sum_sub_distrib,← Finset.smul_sum,nearSet,farSet,
    Finset.sum_sdiff_eq_sub (Finset.subset_univ _),Finset.sum_sdiff_eq_sub (Finset.subset_univ _),
    smul_sub]
  abel


end
end NewtonI.Physical.Trial
