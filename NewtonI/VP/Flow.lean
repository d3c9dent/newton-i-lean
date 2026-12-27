import NewtonI.Extended
import CoulombR3.Section2.RoughFieldData

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
BackgroundShear, BackgroundFlow, BackgroundTransport, BackgroundExtension. -/
open CoulombR3.Section1 CoulombR3.Section2

/- BackgroundShear -/
section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace NewtonI.VP
noncomputable section

def shear (t : ℝ) (z : PhasePoint) : PhasePoint := (z.1 + t • z.2,z.2)
theorem shear_cont (t : ℝ) : Continuous (shear t) := by unfold shear; fun_prop

theorem shear_volume (t : ℝ) : MeasurePreserving (shear t) volume volume := by
  have h : MeasurePreserving (fun z : PhasePoint => (z.1,z.2+t • z.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure R3)).skew_product
      (g := fun v x => x + t • v) (by unfold uncurry; fun_prop)
      (Eventually.of_forall fun v => (measurePreserving_add_right volume (t • v)).map_eq)
  rw [Measure.volume_eq_prod R3 R3]
  exact (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
    (h.comp (Measure.measurePreserving_swap (μ := volume) (ν := volume)))

theorem shear_density (t : ℝ) (f : PhasePoint → ℝ) (hf : Measurable f) :
    Measure.map (shear t) (phaseDensity f) = phaseDensity (fun z => f (shear (-t) z)) := by
  ext E hE
  rw [Measure.map_apply (shear_cont t).measurable hE,phaseDensity,phaseDensity,
    withDensity_apply _ ((shear_cont t).measurable hE),withDensity_apply _ hE,
    ← lintegral_indicator ((shear_cont t).measurable hE),← lintegral_indicator hE]
  let F := E.indicator fun z => ENNReal.ofReal (f (shear (-t) z))
  have hm : Measurable F := (hf.comp (shear_cont (-t)).measurable).ennreal_ofReal.indicator hE
  have he : ∫⁻ x, F (shear t x) = ∫⁻ x, F x := by
    rw [← lintegral_map hm (shear_cont t).measurable,(shear_volume t).map_eq]
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro z
  have hi : shear (-t) (shear t z) = z := by simp [shear,neg_smul]
  simp only [F,indicator,mem_preimage,hi] <;> rfl

variable (B : NewtonBackground)
def density (t : ℝ) (z : PhasePoint) := if t < 0 then B.f 0 (shear (-t) z) else B.f t z
theorem density_support {a t : ℝ} (ha : a ≤ B.T) (ht : t ∈ Icc (-a) B.T)
    (z : PhasePoint) (hz : density B t z ≠ 0) :
    ‖z.1‖ + ‖z.2‖ ≤ B.C0 + B.C0 + B.Emax := by
  unfold density at hz
  split at hz
  · rename_i h
    have hh := B.hf_support 0 ⟨le_rfl,B.hT.le⟩ _ hz
    change ‖z.1 + (-t) • z.2‖ + ‖z.2‖ ≤ B.C0 at hh
    have hv : ‖(-t) • z.2‖ ≤ ‖z.2‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (neg_pos.mpr h)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1,B.hT_le_one])
    have hx := norm_sub_le (z.1 + (-t) • z.2) ((-t) • z.2)
    rw [add_sub_cancel_right] at hx
    linarith [norm_nonneg (z.1 + (-t) • z.2),B.hEmax]
  · rename_i h
    linarith [B.hf_support t ⟨le_of_not_gt h,ht.2⟩ z hz,B.hC0,B.hEmax]
end
end NewtonI.VP
end

/- BackgroundFlow -/
section
open MeasureTheory Set Filter Function
open scoped Interval
namespace NewtonI.VP
noncomputable section
variable (B : NewtonBackground)
def rhs (t : ℝ) (z : PhasePoint) : PhasePoint :=
  (z.2, if t < 0 then 0 else B.E t z.1)

theorem lip (t : ℝ) (x y : PhasePoint) :
    ‖rhs B t x - rhs B t y‖ ≤ max 1 B.L0 * ‖x-y‖ := by
  apply max_le
  · exact (show ‖x.2-y.2‖ ≤ ‖x-y‖ from le_max_right ..).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
  · by_cases ht : t < 0
    · simp [rhs,ht]
    · simpa only [rhs,if_neg ht,Prod.snd_sub] using
        (B.hE_lip_global t x.1 y.1).trans
          (mul_le_mul (le_max_right (1:ℝ) B.L0) (show ‖x.1-y.1‖ ≤ ‖x-y‖ from le_max_left ..)
            (norm_nonneg _) (zero_le_one.trans (le_max_left ..)))

theorem integrable {a : ℝ} (ha : 0 ≤ a) (x : ℝ → PhasePoint)
    (hx : ContinuousOn x (Icc (-a) B.T)) :
    IntegrableOn (fun t => rhs B t (x t)) (Icc (-a) B.T) := by
  refine (hx.snd.integrableOn_Icc).prodMk ?_
  change IntegrableOn (fun t => if t < 0 then (0:R3) else B.E t (x t).1) _ _
  have he : Icc (-a) B.T = Ico (-a) 0 ∪ Icc 0 B.T := by
    ext t
    simp only [mem_Icc,mem_union,mem_Ico]
    grind [B.hT]
  rw [he]
  apply IntegrableOn.union
  · refine (integrableOn_zero (s := Ico (-a) 0) (μ := volume)).congr_fun ?_ measurableSet_Ico
    intro t ht
    simp [ht.2]
  · have hc : ContinuousOn (fun t => B.E t (x t).1) (Icc 0 B.T) :=
      B.hE_cont.comp (continuousOn_id.prodMk (hx.fst.mono (Icc_subset_Icc_left (neg_nonpos.mpr ha))))
        (fun _ ht => ⟨ht,trivial⟩)
    refine hc.integrableOn_Icc.congr_fun ?_ measurableSet_Icc
    intro t ht
    simp [not_lt.mpr ht.1]

variable {a : ℝ} (ha : 0 ≤ a)
def flow {t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (-a) B.T) :
    RoughIntegralFlow (-a) B.T t (rhs B) :=
  RoughIntegralFlow.construct ht (zero_le_one.trans (le_max_left ..)) _ (integrable B ha)
    (fun t _ => lip B t)

def psi (ha : 0 ≤ a) (t u : ℝ) (z : PhasePoint) : PhasePoint :=
  if ht : t ∈ Icc (-a) B.T then
    if u ∈ Icc (-a) B.T then (flow B ha ht).atPhase z u else z
  else z

theorem psi_eq {t u : ℝ} (ht : t ∈ Icc (-a) B.T) (hu : u ∈ Icc (-a) B.T) (z : PhasePoint) :
    psi B ha t u z = (flow B ha ht).atPhase z u := by simp [psi,ht,hu]

theorem psi_meas (t u : ℝ) : Measurable (psi B ha t u) := by
  by_cases ht : t ∈ Icc (-a) B.T
  · by_cases hu : u ∈ Icc (-a) B.T
    · have hl : LipschitzWith ⟨Real.exp (max 1 B.L0 * |u-t|),Real.exp_nonneg _⟩ (psi B ha t u) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [psi_eq B ha ht hu,psi_eq B ha ht hu,dist_eq_norm,dist_eq_norm,mul_comm]
        exact (flow B ha ht).phase_lipschitz ht (zero_le_one.trans (le_max_left ..))
          (integrable B ha) (fun t _ => lip B t) x y u hu
      exact hl.continuous.measurable
    · rw [show psi B ha t u = id by ext z <;> simp [psi,ht,hu] ]; exact measurable_id
  · rw [show psi B ha t u = id by ext z <;> simp [psi,ht] ]; exact measurable_id

theorem ode {t u : ℝ} (ht : t ∈ Icc (-a) B.T) (hu : u ∈ Icc (-a) B.T) (z : PhasePoint) :
    (psi B ha t u z).1 - z.1 = (∫ r in t..u, (psi B ha t r z).2) ∧
    (psi B ha t u z).2 - z.2 =
      ∫ r in t..u, if r < 0 then (0:R3) else B.E r (psi B ha t r z).1 := by
  let U := flow B ha ht
  have hsub := uIcc_subset_Icc ht hu
  have hi := ((integrable B ha _ (U.continuousOn z)).mono_set hsub).intervalIntegrable
  have eq := U.equation z u hu
  rw [psi_eq B ha ht hu]
  change U.atPhase z u = _ at eq
  have he : U.atPhase z u - z = ∫ r in t..u, rhs B r (U.atPhase z r) := by
    rw [eq,add_sub_cancel_left]
  constructor
  · have h := congrArg (ContinuousLinearMap.fst ℝ R3 R3) he
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi] at h
    refine h.trans (intervalIntegral.integral_congr ?_)
    intro r hr
    dsimp only
    rw [psi_eq B ha ht (hsub hr)]
    rfl
  · have h := congrArg (ContinuousLinearMap.snd ℝ R3 R3) he
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi] at h
    refine h.trans (intervalIntegral.integral_congr ?_)
    intro r hr
    dsimp only
    rw [psi_eq B ha ht (hsub hr)]
    rfl
end
end NewtonI.VP
end

/- BackgroundTransport -/
section
open MeasureTheory Set Filter Function
open scoped Interval
namespace NewtonI.VP
noncomputable section
variable (B : NewtonBackground) {a : ℝ} (ha : 0 ≤ a)

theorem zero_mem (ha : 0 ≤ a) : (0:ℝ) ∈ Icc (-a) B.T := ⟨neg_nonpos.mpr ha,B.hT.le⟩

theorem restart {t u : ℝ} (ht : t ∈ Icc (-a) B.T) (hu : u ∈ Icc (-a) B.T) (z : PhasePoint) :
    psi B ha t u (psi B ha 0 t z) = psi B ha 0 u z := by
  have h := zero_mem B ha
  rw [psi_eq B ha h ht,psi_eq B ha ht hu,psi_eq B ha h hu]
  exact (flow B ha h).restart (flow B ha ht) h ht (zero_le_one.trans (le_max_left ..))
    (integrable B ha) (fun t _ => lip B t) z hu

def positive : RoughIntegralFlow 0 B.T 0 (rhs B) where
  atPhase z t := B.Φ t z
  continuousOn z := (B.hΦ_cont_pos z).prodMk (B.hΦ_cont_vel z)
  equation z t ht := by
    have hh := integrable B (le_refl (0:ℝ))
    rw [neg_zero] at hh
    have h := hh (fun t => B.Φ t z) ((B.hΦ_cont_pos z).prodMk (B.hΦ_cont_vel z))
    have hi := (h.mono_set (uIcc_subset_Icc (show (0:ℝ) ∈ Icc 0 B.T from ⟨le_rfl,B.hT.le⟩) ht)).intervalIntegrable
    apply Prod.ext
    · change (B.Φ t z).1 = z.1 + (ContinuousLinearMap.fst ℝ R3 R3) (∫ u in (0:ℝ)..t, rhs B u (B.Φ u z))
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi,add_comm,← sub_eq_iff_eq_add]
      exact B.hΦ_ode_pos t ht z
    · change (B.Φ t z).2 = z.2 + (ContinuousLinearMap.snd ℝ R3 R3) (∫ u in (0:ℝ)..t, rhs B u (B.Φ u z))
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi,add_comm,← sub_eq_iff_eq_add]
      refine (B.hΦ_ode_vel t ht z).trans (intervalIntegral.integral_congr ?_)
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      change B.E u _ = if u < 0 then (0:R3) else _
      rw [if_neg (not_lt.mpr hu.1)]

theorem forward {t : ℝ} (ht : t ∈ Icc 0 B.T) (z : PhasePoint) :
    psi B ha 0 t z = B.Φ t z := by
  have h := zero_mem B ha
  have sub : Icc 0 B.T ⊆ Icc (-a) B.T := Icc_subset_Icc_left h.1
  let U := flow B ha h
  let V : RoughIntegralFlow 0 B.T 0 (rhs B) :=
    ⟨U.atPhase,fun z => (U.continuousOn z).mono sub,fun z t ht => U.equation z t (sub ht)⟩
  have h0 : (0:ℝ) ∈ Icc 0 B.T := ⟨le_rfl,B.hT.le⟩
  have hh := integrable B (le_refl (0:ℝ))
  rw [neg_zero] at hh
  have e := V.restart (positive B) h0 h0 (zero_le_one.trans (le_max_left ..))
    hh (fun t _ => lip B t) z ht
  rw [V.initial h0] at e
  rw [psi_eq B ha h (sub ht)]
  exact e.symm

theorem backward {t : ℝ} (ht : t ∈ Icc (-a) 0) (z : PhasePoint) :
    psi B ha 0 t z = shear t z := by
  have h := zero_mem B ha
  have sub : Icc (-a) 0 ⊆ Icc (-a) B.T := Icc_subset_Icc_right B.hT.le
  have vel (u : ℝ) (hu : u ∈ Icc (-a) 0) : (psi B ha 0 u z).2 = z.2 := by
    have eq := (ode B ha h (sub hu) z).2
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hu.2,
      ← integral_Ico_eq_integral_Ioc] at eq
    have hz : (∫ r in Ico u (0:ℝ), if r < 0 then (0:R3) else B.E r (psi B ha 0 r z).1) =
        ∫ _ in Ico u (0:ℝ), (0:R3) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro r hr
      simp [hr.2]
    rw [hz,integral_zero,neg_zero] at eq
    exact sub_eq_zero.mp eq
  refine Prod.ext ?_ (vel t ht)
  have eq := (ode B ha h (sub ht) z).1
  have hh : (∫ r in (0:ℝ)..t, (psi B ha 0 r z).2) = ∫ _ in (0:ℝ)..t, z.2 :=
    intervalIntegral.integral_congr fun r hr => vel r (uIcc_subset_Icc ⟨h.1,le_rfl⟩ ht hr)
  rw [hh,intervalIntegral.integral_const,sub_zero,sub_eq_iff_eq_add,add_comm] at eq
  exact eq

theorem joint : Measurable (fun p : ℝ × PhasePoint => psi B ha 0 p.1 p.2) := by
  have eq : (fun p : ℝ × PhasePoint => psi B ha 0 p.1 p.2) =
      fun p => if p.1 ∈ Icc (-a) B.T then
        if p.1 < 0 then shear p.1 p.2 else B.Φ p.1 p.2 else p.2 := by
    funext p
    by_cases h : p.1 ∈ Icc (-a) B.T
    · rw [if_pos h]
      split
      · rename_i hn; exact backward B ha ⟨h.1,hn.le⟩ _
      · rename_i hn; exact forward B ha ⟨le_of_not_gt hn,h.2⟩ _
    · simp [psi,h,zero_mem B ha]
  rw [eq]
  exact Measurable.ite (measurable_fst measurableSet_Icc)
    (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      (by unfold shear; fun_prop) B.hΦ_joint) measurable_snd

theorem transport {t : ℝ} (ht : t ∈ Icc (-a) B.T) :
    Measure.map (psi B ha 0 t) (phaseDensity (B.f 0)) = phaseDensity (density B t) := by
  by_cases hn : t < 0
  · rw [show psi B ha 0 t = shear t from funext (backward B ha ⟨ht.1,hn.le⟩)]
    rw [show density B t = (fun z => B.f 0 (shear (-t) z)) by funext z; simp [density,hn] ]
    exact shear_density t (B.f 0) (B.hf_meas 0)
  · have hp : t ∈ Icc 0 B.T := ⟨le_of_not_gt hn,ht.2⟩
    rw [show psi B ha 0 t = B.Φ t from funext (forward B ha hp)]
    rw [show density B t = B.f t by funext z; simp [density,hn] ]
    exact B.hΦ_transport t hp
end
end NewtonI.VP
end

/- BackgroundExtension -/
section
open MeasureTheory Set Filter Function
namespace NewtonI.VP
noncomputable section

/-- The time window and field norm of eq:fieldnorm. -/
structure FieldWindow (B : NewtonBackground) where
  a : ℝ
  ha : 0 < a
  ht : a ≤ B.T
  D : ℝ → ℝ
  nn : ∀ t ∈ Icc 0 B.T, 0 ≤ D t
  int : IntegrableOn D (Icc 0 B.T)
  lip : ∀ t ∈ Icc 0 B.T, ∀ x y, ‖B.E t x - B.E t y‖ ≤ D t * ‖x-y‖
  budget : ∫ t in Icc 0 B.T, (t+a)*D t ≤ 1/16

variable {B : NewtonBackground}
def extend (W : FieldWindow B) : NewtonExtended where
  toNewtonBackground := B
  Tbar := W.a
  hTbar := W.ha
  hTbar_le := W.ht
  D0 := (Icc 0 B.T).indicator W.D
  hD0_nn t := by
    by_cases h : t ∈ Icc 0 B.T
    · simpa [h] using W.nn t h
    · simp [h]
  hD0_zero t h := indicator_of_notMem (fun ht : t ∈ Icc 0 B.T => not_lt.mpr ht.1 h) _
  hD0_int := W.int.congr_fun (fun t ht => (indicator_of_mem ht W.D).symm) measurableSet_Icc
  hE_lip_D0 t ht x y := by rw [indicator_of_mem ht]; exact W.lip t ht x y
  hfield := by
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Icc ?_)) W.budget
    intro t ht
    simp [ht]
  Ψ := psi B W.ha.le
  hΨ_meas := psi_meas B W.ha.le
  hΨ0_joint_meas := joint B W.ha.le
  hΨ_self t z := by
    by_cases h : t ∈ Icc (-W.a) B.T
    · rw [psi_eq B W.ha.le h h]; exact (flow B W.ha.le h).initial h z
    · simp [psi,h]
  hΨ_zero _ ht := forward B W.ha.le ht
  hΨ_comp _ ht _ hu := restart B W.ha.le ht hu
  hΨ_cont_pos _ ht z := ((flow B W.ha.le ht).continuousOn z).fst.congr
    (fun _ hu => congrArg Prod.fst (psi_eq B W.ha.le ht hu z))
  hΨ_cont_vel _ ht z := ((flow B W.ha.le ht).continuousOn z).snd.congr
    (fun _ hu => congrArg Prod.snd (psi_eq B W.ha.le ht hu z))
  hΨ_ode_pos _ ht _ hu z := (ode B W.ha.le ht hu z).1
  hΨ_ode_vel _ ht _ hu z := (ode B W.ha.le ht hu z).2
  fExt := density B
  hfExt_meas t := by
    by_cases h : t < 0
    · exact (show density B t = (B.f 0 ∘ shear (-t)) by funext z; simp [density,h]) ▸
        ((B.hf_meas 0).comp (shear_cont (-t)).measurable)
    · rw [show density B t = B.f t by funext z; simp [density,h] ]; exact B.hf_meas t
  hfExt_nn t ht z := by
    unfold density
    split
    · exact B.hf_nonneg 0 ⟨le_rfl,B.hT.le⟩ _
    · rename_i h; exact B.hf_nonneg t ⟨le_of_not_gt h,ht.2⟩ _
  hfExt_bound t ht z := by
    unfold density
    split
    · exact B.hf_bound 0 ⟨le_rfl,B.hT.le⟩ _
    · rename_i h; exact B.hf_bound t ⟨le_of_not_gt h,ht.2⟩ _
  hfExt_support _ ht := density_support B W.ht ht
  hΨ_transport _ ht := transport B W.ha.le ht
end
end NewtonI.VP
end
