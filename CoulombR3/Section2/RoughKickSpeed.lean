import CoulombR3.Section2.RoughFixedEnds
open Set SimpleGraph MeasureTheory Function
open scoped ENNReal Interval
namespace CoulombR3.Section2
open CoulombR3.Section1

theorem rough_interval_mass {a b s t : ℝ} {f : ℝ → R3}
    (hi : IntegrableOn f (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖∫ r in s..t, f r‖ ≤ ∫ r in Icc a b, ‖f r‖ := by
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  exact setIntegral_mono_set hi.norm (Filter.Eventually.of_forall fun r => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ h => uIcc_subset_Icc hs ht (uIoc_subset_uIcc h))

theorem rough_launch_speed (B : RoughSpatialField)
    {a b s t : ℝ} {f : ℝ → R3} (hi : IntegrableOn f (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (q : PhasePoint) :
    ‖((B.flow hs hi).atPhase q t).2‖ ≤ ‖q.2‖ + B.bound * (b-a) + ∫ r in Icc a b, ‖f r‖ := by
  let F := B.flow hs hi
  let φ r := B.phase f r (F.atPhase q r)
  have hint : IntegrableOn φ (Icc a b) := B.phase_integrable hi (F.continuousOn q)
  let snd := ContinuousLinearMap.snd ℝ R3 R3
  have hφ : IntegrableOn (fun r => snd (φ r)) (Icc a b) := hint.snd
  have hB : IntegrableOn (fun _ : ℝ => B.bound) (Icc a b) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hh := setIntegral_mono_on hφ.norm (hB.add hi.norm) measurableSet_Icc
    (fun r _ => (norm_add_le (B.value r (F.atPhase q r).1) (f r)).trans
      (add_le_add (B.value_bound _ _) le_rfl))
  simp only [Pi.add_apply] at hh
  rw [integral_add hB hi.norm,setIntegral_const,smul_eq_mul,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr (hs.1.trans hs.2))] at hh
  have eq : (F.atPhase q t).2 = q.2 + ∫ r in s..t, snd (φ r) := by
    rw [F.equation q t ht,snd.intervalIntegral_comp_comm
      (hint.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable]
    rfl
  change ‖(F.atPhase q t).2‖ ≤ _
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add le_rfl
    ((rough_interval_mass hφ hs ht).trans hh)).trans (by rw [add_assoc,mul_comm (b-a)]))

theorem rough_kick_size {a b K d : ℝ} {f : RoughPin → ℝ → R3} {x : RoughPin}
    (hi : IntegrableOn (f x) (Icc a b)) (hs : x.1 ∈ Icc a b)
    (ht : x.1+d ∈ Icc a b)
    (hm : ‖x.2.2‖ + (∫ r in Icc a b, ‖f x r‖) ≤ K) :
    ‖roughKick f d x‖ ≤ 2*K := by
  unfold roughKick
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith [rough_interval_mass hi hs ht, norm_nonneg x.2.2]
end CoulombR3.Section2
