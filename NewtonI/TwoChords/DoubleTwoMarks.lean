-- Adapted from CoulombR3/Section3/DoubleTwoMarks.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoubleBridge
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {i j k n l : ℕ}
    {x y z u v : V} {s t a b c p q r d g h w C R K T N M Q W : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {f : ℝ → ℝ → PhasePoint → ℝ≥0∞}
    {p' q' t' x₁ x₂ y₁ y₂ : ℝ} {L₀ : ℝ≥0∞}

variable {m σ τ ξ δ β γ : ℝ} {E : Set PhasePoint}
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)

variable (cut : Cutoffs b β R) (rg : Ranges p q p' q')
    (rad : Radius b R p q p' q' r σ δ γ) (cp : 0 < C)

variable {F G₁ : PhasePoint → ℝ → ℝ≥0∞}
    (mF : Measurable (uncurry F)) (mG : Measurable (uncurry G₁))
    (mj : MeasurableSet J) (sub : J ⊆ B.interval)
    (top : ∀ z t t', F z t * G₁ z t' ≤ ENNReal.ofReal (weightPair p q p' q'))
    (seen : ∀ z, ∀ t ∈ J, ∀ t' ∈ J, F z t ≠ 0 → G₁ z t' ≠ 0 →
      Pinned C p q p' q' σ X (path B data.field z) Z t t')

include mF mG in
lemma mark_swap (J : Set ℝ) :
    (∫⁻ z, (∫⁻ t in J, F z t) * (∫⁻ t' in J, G₁ z t')) =
      ∫⁻ t in J, ∫⁻ t' in J, ∫⁻ z, F z t * G₁ z t' := by
  have mg : Measurable (fun z => ∫⁻ t' in J, G₁ z t') := mG.lintegral_prod_right'
  simp_rw [←lintegral_mul_const _ (show Measurable (F _) from mF.of_uncurry_left)]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro t
    simp_rw [←lintegral_const_mul _ (show Measurable (G₁ _) from mG.of_uncurry_left)]
    exact lintegral_lintegral_swap
      (show Measurable (fun z : PhasePoint × ℝ => F z.1 t * G₁ z.1 z.2) from
        (mF.comp (measurable_fst.prodMk measurable_const)).mul mG).aemeasurable
  exact (mF.mul (mg.comp measurable_fst)).aemeasurable

variable (hb : 0 < b)
include rg rad cp hb mF mG mj sub top seen in
lemma path_bound :
    (∫⁻ z, (∫⁻ t in J, F z t) * (∫⁻ t' in J, G₁ z t')) ≤
      ENNReal.ofReal (kernelFactor (2*C) * γ) * peak J b δ X Z := by
  rw [mark_swap mF mG]
  refine collapse (data:=data) (by positivity : 0 < 2*C) rg.rad rg.rad' rad.time rg.sp rg.sp' rad.speed hb
    rad.wide rad.price rad.gain.le mj sub (fun t t' =>
      (mF.comp (measurable_id.prodMk (measurable_const (a:=t)))).mul
        (mG.comp (measurable_id.prodMk (measurable_const (a:=t'))))) ?_
  intro t ht t' ht'
  exact bound_of_pinned rg rad cp (fun z => top z t t') (fun z h =>
    seen z _ ht _ ht' (left_ne_zero_of_mul h) (right_ne_zero_of_mul h))

end
end NewtonI.TwoChords
