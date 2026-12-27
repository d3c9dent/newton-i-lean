import CoulombR3.Section2.BackgroundShear
import CoulombR3.Section2.BackgroundFlow
open MeasureTheory Set Filter Function
open scoped Interval
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
variable (B : VlasovBackground) {a : ℝ} (ha : 0 ≤ a)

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
end CoulombR3.Section2.Background
