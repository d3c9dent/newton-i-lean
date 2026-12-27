import NewtonI.VP.Constants

/-! Newton-I §1.1. A priori estimates on any smooth prefix. The two
quantities used for continuation are integrals of spatial suprema.
Thus continuity of the suprema themselves is not required. -/
open MeasureTheory Set Filter Function Metric
open scoped Topology
open CoulombR3.Section1 CoulombR3.Section2.Background
namespace NewtonI.VP
open Picard
noncomputable section
set_option maxHeartbeats 1200000

theorem supE_integrable {T M : ℝ} (ht : 0 ≤ T) {J : ℝ → R3 → R3}
    (hc : ContinuousOn (uncurry J) (Icc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖J t x‖ ≤ M) :
    IntegrableOn (fun t => ⨆ x, ‖J t x‖) (Icc 0 T) := by
  let p := fun t : ℝ => max 0 (min T t)
  have hp : Continuous p := by unfold p; fun_prop
  have hm (t) : p t ∈ Icc 0 T := ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩
  have bdd (t) : BddAbove (range fun x => ‖J (p t) x‖) := ⟨M,by
    rintro _ ⟨x,rfl⟩
    exact hb _ (hm t) x⟩
  have hl : LowerSemicontinuous (fun t => ⨆ x, ‖J (p t) x‖) := by
    apply lowerSemicontinuous_ciSup (f := fun x t => ‖J (p t) x‖) bdd
    intro x
    exact (hc.comp_continuous (hp.prodMk continuous_const) (fun t => ⟨hm t,mem_univ x⟩)).norm.lowerSemicontinuous
  have hi : IntegrableOn (fun t => ⨆ x, ‖J (p t) x‖) (Icc 0 T) := by
    refine (integrableOn_const (C := M) (isCompact_Icc (a := 0) (b := T)).measure_lt_top.ne).mono'
      hl.measurable.aestronglyMeasurable (Eventually.of_forall ?_)
    intro t
    rw [Real.norm_of_nonneg ((norm_nonneg (J (p t) 0)).trans (le_ciSup (bdd t) 0))]
    exact ciSup_le (hb _ (hm t))
  exact hi.congr_fun (fun t h => by simp [p,min_eq_right h.2,max_eq_right h.1]) measurableSet_Icc

namespace ClassicalDensity
variable {T : ℝ} (P : ClassicalDensity T)

def E₀ (s : ℝ) := ⨆ x, ‖selfField P.f s x‖
def imp (s : ℝ) := ∫ r in (0:ℝ)..s, P.E₀ r
def jac (s : ℝ) := ∫ r in (0:ℝ)..s, P.D₀ r

lemma E_le {s : ℝ} (hs : s ∈ Icc 0 T) (x : R3) :
    ‖selfField P.f s x‖ ≤ P.E₀ s := by
  exact le_ciSup (show BddAbove (range fun y => ‖selfField P.f s y‖) from
    ⟨P.M,by rintro _ ⟨y,rfl⟩; exact P.be s hs y⟩) x

lemma E_int {s : ℝ} (hs : s ∈ Icc 0 T) : IntegrableOn P.E₀ (Icc 0 s) :=
  (supE_integrable (hs.1.trans hs.2) P.ce P.be).mono_set (Icc_subset_Icc_right hs.2)

lemma D_int {s : ℝ} (hs : s ∈ Icc 0 T) : IntegrableOn P.D₀ (Icc 0 s) :=
  ((sup_integrable (hs.1.trans hs.2) P.cj P.bj).congr_fun
    (fun t h => (P.d_eq t h).symm) measurableSet_Icc).mono_set (Icc_subset_Icc_right hs.2)

lemma imp_cont (h : 0 ≤ T) : ContinuousOn P.imp (Icc 0 T) := by
  have hi : IntervalIntegrable P.E₀ volume 0 T :=
    (show IntegrableOn P.E₀ (uIcc 0 T) by
      rw [uIcc_of_le h]; exact P.E_int ⟨h,le_rfl⟩).intervalIntegrable
  unfold imp
  simpa only [uIcc_of_le h] using intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
lemma jac_cont (h : 0 ≤ T) : ContinuousOn P.jac (Icc 0 T) := by
  have hi : IntervalIntegrable P.D₀ volume 0 T :=
    (show IntegrableOn P.D₀ (uIcc 0 T) by
      rw [uIcc_of_le h]; exact P.D_int ⟨h,le_rfl⟩).intervalIntegrable
  unfold jac
  simpa only [uIcc_of_le h] using intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc

lemma field_budget {s : ℝ} (hs : s ∈ Icc 0 T) :
    (∫ r in Icc 0 s, (r+s)*P.D₀ r) ≤ 2*s*P.jac s := by
  have hi := P.D_int hs
  have hc : ContinuousOn (fun r : ℝ => r+s) (Icc 0 s) := by fun_prop
  rw [jac,intervalIntegral.integral_of_le hs.1,← integral_Icc_eq_integral_Ioc,← integral_const_mul]
  exact setIntegral_mono_on (hi.continuousOn_mul hc isCompact_Icc)
    (hi.const_mul _) measurableSet_Icc fun r hr => mul_le_mul_of_nonneg_right
      (by linarith [hr.2]) ((norm_nonneg _).trans (P.bd _ (Icc_subset_Icc_right hs.2 hr) 0))

lemma mild : Mild (P.f 0) P.c₀ P.cf T P.f := by
  simpa only [show Picard.shift P 0 = P.f by funext t; simp [Picard.shift]] using
    Picard.shifted P (s:=0) (d:=T) le_rfl (by simp) le_rfl le_rfl

/-- Every phase at time t has an initial point with equal density.
The velocity difference is bounded by the time integral of the field norm. -/
lemma back_label {t : ℝ} (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    ∃ w, P.f 0 w = P.f t z ∧ ‖w.2 - z.2‖ ≤ P.imp t := by
  let U := P.mild.toBox.flow ht
  let y := U.atPhase z
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  refine ⟨y 0,P.mild.along ht z 0 h0,?_⟩
  have hc : ContinuousOn y (Icc 0 T) := U.continuousOn z
  have hi := ((P.mild.toBox.vi y hc).mono_set (uIcc_subset_Icc ht h0)).intervalIntegrable
  have eq := congrArg (ContinuousLinearMap.snd ℝ R3 R3) (U.equation z 0 h0)
  rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi] at eq
  have eq' : (y 0).2 - z.2 = ∫ r in t..0, selfField P.f r (y r).1 := by
    exact sub_eq_iff_eq_add'.mpr eq
  rw [eq',intervalIntegral.integral_symm,norm_neg,imp]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [uIoc_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  have hcf : ContinuousOn (fun r => selfField P.f r (y r).1) (Icc 0 t) :=
    (P.ce.comp (continuousOn_id.prodMk hc.fst)
      (fun _ hr => ⟨hr,trivial⟩)).mono (Icc_subset_Icc_right ht.2)
  exact setIntegral_mono_on (hcf.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((P.E_int ht).mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    (fun r hr => P.E_le ⟨hr.1.le,hr.2.trans ht.2⟩ _)

variable (I : Initial)

lemma mass_on_prefix (h0 : P.f 0 = I.p) {t : ℝ} (ht : t ∈ Icc 0 T) (hT : T ≤ I.T₀)
    (hj : P.jac t ≤ I.H * I.T₀) : (∫ z, P.f t z) = 1 := by
  rcases ht.1.eq_or_lt with e | hp
  · rw [← e,h0]
    exact density_mass I.smooth.continuous I.nn I.prob
  have ht' := ht.2.trans hT
  have hb : (∫ r in Icc 0 t, (r+t)*P.D₀ r) ≤ 1/16 := by
    refine (P.field_budget ht).trans ?_
    calc
      _ ≤ 2*I.T₀*(I.H*I.T₀) := by
        have := I.H_pos
        have := I.T_pos
        exact (mul_le_mul_of_nonneg_left hj (by positivity)).trans (by gcongr)
      _ ≤ 1/16 := by linarith [I.quadratic_time]
  let D := (P.shorten ht.2).positive hp le_rfl (ht'.trans I.T_one) hb
  have he : t ∈ Icc 0 t := ⟨hp.le,le_rfl⟩
  have hm := D.solution.transport he
  have hprob : IsProbabilityMeasure (phaseDensity (D.solution.f t)) := by
    rw [← hm]
    exact (Measure.isProbabilityMeasure_map_iff (D.solution.preserves he).measurable.aemeasurable).mpr D.prob
  exact density_mass (P.jet.slice ht) (P.nonneg t ht) hprob

lemma lip_on_prefix (h0 : P.f 0 = I.p) {t : ℝ} (ht : t ∈ Icc 0 T) (hT : T ≤ I.T₀)
    (hj : P.jac t ≤ I.H * I.T₀) (z w : PhasePoint) :
    ‖P.f t z - P.f t w‖ ≤ 2*I.D * ‖z-w‖ := by
  have hD := I.D_nn
  have hl := gradient_control (P.shorten ht.2) ht.1
    (show 0 ≤ I.D * Real.sqrt 2 by positivity)
    (by change ∀ z w, ‖P.f 0 z-P.f 0 w‖ ≤ _; rw [h0]; exact I.lip) z w
  have hle : t + P.jac t ≤ Real.log 2 / 2 :=
    (add_le_add (ht.2.trans hT) hj).trans I.gradient_time
  have hh := Real.exp_le_exp.mpr hle
  rw [Real.exp_half,Real.exp_log (by norm_num : (0:ℝ) < 2)] at hh
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ I.D*Real.sqrt 2)).trans_eq
    (by rw [mul_assoc,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_comm])

lemma speed_on_prefix (h0 : P.f 0 = I.p) {t : ℝ} (ht : t ∈ Icc 0 T)
    (he : P.imp t ≤ 1) (z) (hz : P.f t z ≠ 0) : ‖z.2‖ ≤ I.V₀+1 := by
  obtain ⟨w,hw,hle⟩ := P.back_label ht z
  rw [h0] at hw
  rw [norm_sub_rev] at hle
  exact (norm_le_norm_add_norm_sub' z.2 w.2).trans
    (add_le_add (I.speed_le w (hw ▸ hz)) (hle.trans he))

lemma improve (h0 : P.f 0 = I.p) {t : ℝ} (ht : t ∈ Icc 0 T) (hT : T ≤ I.T₀)
    (he : P.imp t ≤ 1) (hj : P.jac t ≤ I.H * I.T₀) :
    P.E₀ t ≤ I.M ∧ P.D₀ t ≤ 2+4*Real.pi*I.A*(2*I.D) := by
  have hm := P.mass_on_prefix I h0 ht hT hj
  have hs := P.speed_on_prefix I h0 ht he
  have hf : ∀ z, P.f t z ≤ I.F := by
    intro z
    obtain ⟨w,hw,_⟩ := P.back_label ht z
    rw [← hw,h0]
    exact I.F_le _
  have := I.V_nn
  have := I.D_nn
  exact ⟨ciSup_le (P.force_bound ht hm I.F_pos.le (by positivity) hf hs),
    P.grad_bound ht hm (by positivity) (by positivity) (P.lip_on_prefix I h0 ht hT hj) hs⟩
end ClassicalDensity
end
end NewtonI.VP
