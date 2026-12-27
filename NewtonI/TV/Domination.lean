import NewtonI.TV.Comparison
import NewtonI.Laws.Markov

/-!
# Domination of the surviving law

Use the unnormalized good part. No lower bound for the probability of
that event is required. The tests of §9.3 will compare its k-marginal
with the product multiplied by the same surviving mass.
-/
open MeasureTheory Set Filter Function
open scoped ENNReal Classical
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8192
variable {n k : ℕ}

theorem Density.map_le (D R : Density) {t c : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    {G : Set (State n)} (hg : MeasurableSet G) (hd : G ⊆ domain t) (hc : 0 ≤ c)
    (h : ∀ x ∈ G, D.tensor x ≤ c * R.tensor (evolve t x)) :
    ((product D.law n).restrict G).map (evolve t) ≤ ENNReal.ofReal c • product R.law n := by
  refine Measure.le_iff.mpr (fun A ha => ?_)
  let S := evolve t ⁻¹' A ∩ G
  have hs : MeasurableSet S := (measurable_evolve hn ht ha).inter hg
  have hS : S ⊆ domain t := inter_subset_right.trans hd
  have hsub : evolve t '' S ⊆ A := by rintro _ ⟨x,hx,rfl⟩; exact hx.1
  have hv := map_volume hn ht hS
  have hi : IntegrableOn R.tensor (evolve t '' S) volume := (R.tensor_integrable n).integrableOn
  have hpi : IntegrableOn (fun x => R.tensor (evolve t x)) S volume :=
    (hv.integrable_comp (R.tensor_meas n).aestronglyMeasurable).mpr hi
  have he : (product D.law n).real S ≤ c * (product R.law n).real A := by
    rw [D.product_real hs,R.product_real ha]
    apply (setIntegral_mono_on (D.tensor_integrable n |>.integrableOn)
      (hpi.const_mul c) hs (fun x hx => h x hx.2)).trans
    rw [integral_const_mul,integral_preserved hv (R.tensor_meas n)]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
      (R.tensor_integrable n |>.integrableOn) (Eventually.of_forall R.tensor_nn)
      (Eventually.of_forall (fun _ h => hsub h))) hc
  rw [Measure.map_apply (measurable_evolve hn ht) ha,
    Measure.restrict_apply (measurable_evolve hn ht ha),smul_apply,smul_eq_mul]
  have he' := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul hc,measureReal_def,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at he'
  exact he'

namespace VP.Picard.Initial
variable (I : Initial) {T t η : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀)
def costConst := 1 + I.full.ratioConst
theorem one_le_costConst : 1 ≤ I.costConst := le_add_of_nonneg_right I.full.ratioConst_pos.le
theorem costConst_pos : 0 < I.costConst := zero_lt_one.trans_le I.one_le_costConst

theorem configuration_ratio (hn : 0 < n) (h : t ∈ Icc 0 T)
    (hη : 0 < η) (hη' : η ≤ 1) {x : State n} (hx : x ∈ (I.ref ht hT).good hn (η^2)) :
    I.initialDensity.tensor x ≤ Real.exp (I.costConst * n * η) *
      (I.auxiliary ht hT h hη).tensor (evolve t x) := by
  let B := I.ref ht hT
  let R := I.auxiliary ht hT h hη
  let q := I.full.ratioConst
  have hq : 0 < q := I.full.ratioConst_pos
  let v (i : Fin n) := η + q * B.err hn x i ^ 2 / η
  have he (i : Fin n) : I.p (x i) ≤ R.f (evolve t x i) * Real.exp (v i) := by
    apply I.single_ratio ht hT h hη hη'
    rw [norm_sub_rev]
    exact (norm_le_phaseError _ _).trans (B.error_at hn hx.1 i h)
  have hs : (∑ i, v i) ≤ I.costConst * n * η := by
    unfold v
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.sum_div,← Finset.mul_sum]
    apply (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (B.sum_err_le hn hx) hq.le) hη.le)).trans
    change (n:ℝ)*η + q * (n * η^2) / η ≤ (1 + q) * n * η
    field_simp
    exact le_of_eq (by ring)
  apply (Finset.prod_le_prod₀ (fun i _ => I.nn (x i)) (fun i _ => he i)).trans
  rw [Finset.prod_mul_distrib,← Real.exp_sum,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (R.tensor_nn _)

def surviving (hn : 0 < n) (u t : ℝ) : Measure (State n) :=
  ((I.iid n).restrict ((I.ref ht hT).good hn u)).map (evolve t)

instance surviving_finite (hn : 0 < n) (u t : ℝ) :
    IsFiniteMeasure (I.surviving ht hT hn u t) := by unfold surviving; infer_instance

theorem regular_prefix (hn : 0 < n) (h : t ∈ Icc 0 T) (u : ℝ) :
    (I.ref ht hT).good hn u ⊆ domain t := fun _ hx => ⟨_,hx.1.choose_spec.mono h.2⟩

theorem surviving_domination (hn : 0 < n) (h : t ∈ Icc 0 T)
    (hη : 0 < η) (hη' : η ≤ 1) :
    I.surviving ht hT hn (η^2) t ≤ ENNReal.ofReal (Real.exp (I.costConst * n * η)) •
      product (I.auxiliary ht hT h hη).law n :=
  I.initialDensity.map_le _ hn h.1 ((I.ref ht hT).measurable_good hn _)
    (I.regular_prefix ht hT hn h _) (Real.exp_pos _).le
    (fun _ hx => I.configuration_ratio ht hT hn h hη hη' hx)

theorem surviving_symmetric (hn : 0 < n) (ht' : 0 ≤ t) (u : ℝ) (σ : Perm n) :
    MeasurePreserving (permute σ) (I.surviving ht hT hn u t) (I.surviving ht hT hn u t) := by
  have hp := symmetric_restrict ((I.ref ht hT).symmetric_good hn u)
    ((I.ref ht hT).measurable_good hn u) I.μ σ
  have he := measurable_evolve hn ht'
  refine ⟨hp.measurable,?_⟩
  unfold surviving iid
  rw [Measure.map_map hp.measurable he,
    show permute σ ∘ evolve t = evolve t ∘ permute σ from
      funext (fun x => (evolve_permute hn ht' σ x).symm),
    ← Measure.map_map he hp.measurable,hp.map_eq]

end VP.Picard.Initial
end
end NewtonI
