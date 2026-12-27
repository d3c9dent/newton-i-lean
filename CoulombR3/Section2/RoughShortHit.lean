import CoulombR3.Section2.RoughShortReturn
import CoulombR3.Section2.RoughPinSections

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- The actual ordinary pin velocity reference law, with a speed
restriction imposed only on the retained launch velocities. -/
theorem roughPin_restricted_hit {R : ℝ} {S : Set R3} {I : Set ℝ}
    {X : R3 → ℝ → R3} {Z : ℝ → R3} {a D p c W : ℝ}
    (hp : 0 < p) (hpD : p ≤ D) (hc : 0 < c) (hW : 0 ≤ W)
    (he : ∀ u v : R3, ∀ t ∈ I, c * |t-a| * ‖u-v‖ ≤ ‖X u t - X v t‖)
    (hx : ∀ u ∈ S, ∀ t ∈ I, ∀ t' ∈ I, ‖X u t - X u t'‖ ≤ W * |t-t'|)
    (hz : ∀ t ∈ I, ∀ t' ∈ I, ‖Z t - Z t'‖ ≤ W * |t-t'|) :
    roughPinVelocityLaw R {u | u ∈ S ∧ ∃ t ∈ I, D ≤ |t-a| ∧ ‖X u t - Z t‖ ≤ p} ≤
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2 + 2 * W) / c)^2 * (p/D)) := by
  apply later_encounter_measure_restricted_le (by positivity [unitBallVolumeR3_nonneg]) _
    hp hpD hc hW he hx hz
  intro q r hr
  rcases hr.eq_or_lt with h | h
  · subst r
    rw [Metric.closedBall_zero,roughPinVelocityLaw]
    have hh := (withDensity_absolutelyContinuous (volume.restrict (Metric.closedBall (0 : R3) R))
      (fun u => ENNReal.ofReal ‖u‖⁻¹)).trans Measure.absolutelyContinuous_restrict
    rw [hh (measure_singleton q)]
    exact bot_le
  · exact roughPinVelocityLaw_ball R q h

/-- An actual forced leg launched at the selected pin time.
The support retains the original global speed condition. -/
theorem RoughShortField.terminal_hit {B : RoughSpatialField} {Tbar T : ℝ}
    (H : RoughShortField B Tbar T) {a D p W R : ℝ}
    (ha : a ∈ Icc (-Tbar) T) {g : ℝ → R3} (hg : IntegrableOn g (Icc (-Tbar) T))
    (x v₀ : R3) {I : Set ℝ} (hI : I ⊆ Icc (-Tbar) T) (Z : ℝ → R3)
    (hp : 0 < p) (hpD : p ≤ D) (hW : 0 ≤ W)
    (hZ : ∀ t ∈ I, ∀ t' ∈ I, ‖Z t - Z t'‖ ≤ W * |t-t'|) :
    let F := (B.flow ha hg).atPhase
    roughPinVelocityLaw R {u |
      (∀ t ∈ Icc (-Tbar) T, ‖(F (x,v₀+u) t).2‖ ≤ W) ∧
      ∃ t ∈ I, D ≤ |t-a| ∧ ‖(F (x,v₀+u) t).1 - Z t‖ ≤ p} ≤
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(14/15))^2 * (p/D)) := by
  intro F
  let S := {u | ∀ t ∈ Icc (-Tbar) T, ‖(F (x,v₀+u) t).2‖ ≤ W}
  let X (u : R3) (t : ℝ) := (F (x,v₀+u) t).1
  have h0 : 0 ∈ Icc (-Tbar) T := ⟨by linarith [H.tbar_pos], H.tbar_pos.le.trans H.tbar_le⟩
  apply roughPin_restricted_hit (S := S) (X := X) hp hpD
    (show (0 : ℝ) < 14/15 by norm_num) hW _ _ hZ
  · intro u v t ht
    have h := H.single_leg ha (hI ht) hg x (v₀+u) (v₀+v)
    simpa only [X,add_sub_add_left_eq_sub] using h
  · intro u hu t ht t' ht'
    let q := F (x,v₀+u) 0
    have he (r : ℝ) (hr : r ∈ Icc (-Tbar) T) :
        (B.flow h0 hg).atPhase q r = F (x,v₀+u) r :=
      B.flow_restart ha h0 hr hg _
    have hl := B.position_speed h0 hg q (fun r hr => by rw [he r hr]; exact hu r hr)
      ⟨t,hI ht⟩ ⟨t',hI ht'⟩
    change ‖((B.flow h0 hg).atPhase q t).1 - ((B.flow h0 hg).atPhase q t').1‖ ≤ _ at hl
    rw [he t (hI ht),he t' (hI ht')] at hl
    exact hl

/-- A fixed successor pin, with a monotone continuation or an
admissible final return, has the same order of ordinary hit cost. -/
theorem RoughShortField.successor_hit {B : RoughSpatialField} {Tbar T : ℝ}
    (H : RoughShortField B Tbar T) {a m D p W R : ℝ}
    (ha : a ∈ Icc (-Tbar) T) (hm : m ∈ Icc (-Tbar) T)
    {g₁ g₂ : ℝ → R3} (hg₁ : IntegrableOn g₁ (Icc (-Tbar) T))
    (hg₂ : IntegrableOn g₂ (Icc (-Tbar) T))
    (x v₀ : R3) (shift : PhasePoint) {I : Set ℝ} (hI : I ⊆ Icc (-Tbar) T) (Z : ℝ → R3)
    (hp : 0 < p) (hpD : p ≤ D) (hW : 0 ≤ W)
    (hroute : ∀ t ∈ I, m ∈ uIcc a t ∨
      (|t-m| ≤ |m-a|/2 ∧
        (Real.exp (max 1 B.lip * (T - (-Tbar))))^2 * |t-m| ≤ |m-a|/4))
    (hZ : ∀ t ∈ I, ∀ t' ∈ I, ‖Z t - Z t'‖ ≤ W * |t-t'|) :
    let F := (B.flow ha hg₁).atPhase
    let G := (B.flow hm hg₂).atPhase
    let X (u : R3) := G (F (x,v₀+u) m + shift)
    roughPinVelocityLaw R {u |
      (∀ t ∈ Icc (-Tbar) T, ‖(X u t).2‖ ≤ W) ∧
      ∃ t ∈ I, D ≤ |t-a| ∧ ‖(X u t).1 - Z t‖ ≤ p} ≤
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(1/3))^2 * (p/D)) := by
  intro F G X
  let S := {u | ∀ t ∈ Icc (-Tbar) T, ‖(X u t).2‖ ≤ W}
  have h0 : 0 ∈ Icc (-Tbar) T := ⟨by linarith [H.tbar_pos], H.tbar_pos.le.trans H.tbar_le⟩
  apply roughPin_restricted_hit (S := S) (X := fun u t => (X u t).1) hp hpD
    (show (0 : ℝ) < 1/3 by norm_num) hW _ _ hZ
  · intro u v t ht
    have h := H.pin_then_return ha hm (hI ht) hg₁ hg₂ shift x (v₀+u) (v₀+v) (hroute t ht)
    simpa only [X,add_sub_add_left_eq_sub] using h
  · intro u hu t ht t' ht'
    let q := X u 0
    have he (r : ℝ) (hr : r ∈ Icc (-Tbar) T) :
        (B.flow h0 hg₂).atPhase q r = X u r :=
      B.flow_restart hm h0 hr hg₂ _
    have hl := B.position_speed h0 hg₂ q (fun r hr => by rw [he r hr]; exact hu r hr)
      ⟨t,hI ht⟩ ⟨t',hI ht'⟩
    change ‖((B.flow h0 hg₂).atPhase q t).1 - ((B.flow h0 hg₂).atPhase q t').1‖ ≤ _ at hl
    rw [he t (hI ht),he t' (hI ht')] at hl
    exact hl

/-- Reassemble the varying pin into the original array. A uniform
velocity fiber bound integrates against the original pin law and pays
only the fixed time-interval length and the density coefficient. -/
theorem rough_ordinary_pin_fiber {a b R : ℝ} (hR : 0 < R)
    (ν : Measure RoughPin) (m : Measure R3) [IsProbabilityMeasure m] {A K : ℝ≥0∞}
    (hν : ν ≤ A • (((volume : Measure ℝ).restrict (Icc a b)).prod
      (m.prod (roughPinVelocityLaw R)))) {E : Set RoughPin} (hE : MeasurableSet E)
    (hfiber : ∀ t ∈ Icc a b, ∀ x,
      roughPinVelocityLaw R {u | (t,x,u) ∈ E} ≤ K) :
    ν E ≤ A * ENNReal.ofReal (b-a) * K := by
  let τ := (volume : Measure ℝ).restrict (Icc a b)
  let v := roughPinVelocityLaw R
  let : IsFiniteMeasure v := ⟨(roughPinVelocityLaw_total hR).trans_lt ENNReal.ofReal_lt_top⟩
  have hE' (t : ℝ) : MeasurableSet ((fun w : R3 × R3 => (t,w)) ⁻¹' E) :=
    (measurable_const.prodMk measurable_id) hE
  have he : (τ.prod (m.prod v)) E ≤ ENNReal.ofReal (b-a) * K := by
    rw [Measure.prod_apply hE]
    calc
      _ ≤ ∫⁻ _t, K ∂τ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Measure.prod_apply (hE' t)]
        exact (lintegral_mono (fun x => hfiber t ht x)).trans_eq (by simp)
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,mul_comm]
  calc
    ν E ≤ (A • (τ.prod (m.prod v))) E := Measure.le_iff'.mp hν E
    _ = A * (τ.prod (m.prod v)) E := rfl
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl he

end CoulombR3.Section2
