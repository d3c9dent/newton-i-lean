import CoulombR3.Section2.ClassicalCharacteristics
import CoulombR3.Section2.BackgroundExtension
open MeasureTheory Set Filter Function
open scoped Interval
namespace CoulombR3.Section2.Background.Solution
open CoulombR3.Section1
noncomputable section
variable {a T : ℝ} (S : Solution a T)

def clippedDensity (t : ℝ) := if t ∈ Icc 0 T then S.f t else 0

theorem f_eq {t : ℝ} (ht : t ∈ Icc 0 T) : S.clippedDensity t = S.f t := by simp [clippedDensity,ht]

theorem e_eq {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) : S.field.value t x = S.E t x := by
  simp [RoughFieldData.field,RoughFieldData.extend,ht]

theorem ode_pos {t : ℝ} (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    (S.Φ t z).1 - z.1 = ∫ r in (0:ℝ)..t, (S.Φ r z).2 := by
  have hi := (((S.tangent z).integrableOn_Icc (μ := volume)).mono_set (uIcc_subset_Icc S.origin ht)).intervalIntegrable
  have he := congrArg (ContinuousLinearMap.fst ℝ R3 R3) (S.eqn z ht)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ hi,add_comm] at he
  exact sub_eq_iff_eq_add.mpr he

theorem ode_vel {t : ℝ} (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    (S.Φ t z).2 - z.2 = ∫ r in (0:ℝ)..t, S.field.value r (S.Φ r z).1 := by
  have hi := (((S.tangent z).integrableOn_Icc (μ := volume)).mono_set (uIcc_subset_Icc S.origin ht)).intervalIntegrable
  have he := congrArg (ContinuousLinearMap.snd ℝ R3 R3) (S.eqn z ht)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ hi,add_comm] at he
  refine (sub_eq_iff_eq_add.mpr he).trans (intervalIntegral.integral_congr ?_)
  exact fun r hr => (S.e_eq (uIcc_subset_Icc S.origin ht hr) _).symm

def base : VlasovBackground where
  T := T
  hT := S.ha.trans_le S.haT
  hT_le_one := S.hT
  L0 := S.C
  hL0 := S.pos
  C0 := S.c₀
  hC0 := S.hc₀
  Emax := S.C
  hEmax := S.pos
  E := S.field.value
  f := S.clippedDensity
  Cf := S.cf
  hCf := S.hcf
  hE_cont := S.ce.congr (fun p hp => S.e_eq hp.1 p.2)
  hE_bound _ _ := S.field.value_bound _
  hE_lip _ _ := S.field.value_lipschitz _
  hE_bound_global := S.field.value_bound
  hE_lip_global := S.field.value_lipschitz
  hE_self t ht x := by rw [S.f_eq ht,S.e_eq ht]; exact S.poisson t ht x
  hf_meas t := by
    unfold clippedDensity
    split
    · exact S.measurable_f (by assumption)
    · exact measurable_const
  hf_nonneg t ht := by rw [S.f_eq ht]; exact S.nonneg t ht
  hf_bound t ht := by rw [S.f_eq ht]; exact S.bounded t ht
  hf_lip t ht x y := by
    rw [S.f_eq ht,← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (S.phaseDeriv t ht z).hasFDerivWithinAt) (fun z _ => S.derivBound t ht z)
      convex_univ (mem_univ y) (mem_univ x)
  hf_support t ht := by rw [S.f_eq ht]; exact S.support t ht
  hf_prob t ht := by
    rw [S.f_eq ht,← S.transport ht]
    exact (Measure.isProbabilityMeasure_map_iff (S.preserves ht).measurable.aemeasurable).mpr S.prob
  Φ := S.Φ
  hΦ_meas t := (S.joint.comp (continuous_const.prodMk continuous_id)).measurable
  hΦ_joint := S.joint.measurable
  hΦ_ode_pos _ ht := S.ode_pos ht
  hΦ_ode_vel _ ht := S.ode_vel ht
  hΦ_cont_pos z := (S.curve z).fst.continuousOn
  hΦ_cont_vel z := (S.curve z).snd.continuousOn
  hΦ_transport t ht := by rw [S.f_eq ht,S.f_eq S.origin]; exact S.transport ht

def window : Window S.base where
  a := a
  ha := S.ha
  ht := S.haT
  D := S.D
  nn t _ := S.nn t
  int := S.integrable
  budget := S.budget
  lip t ht x y := by
    change ‖S.field.value t x - S.field.value t y‖ ≤ _
    rw [S.e_eq ht,S.e_eq ht]
    exact S.lip_bound ht (S.bd t ht) x y

def extended : ExtendedBackground := extend S.window
end
end CoulombR3.Section2.Background.Solution
