-- Adapted from CoulombR3/Section3/DoubleImproved.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoubleComplete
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

include cut rg cp mF mG mj sub top

lemma joined (pay : β ≤ p*q ∨ β ≤ p'*q')
    (use₁ : ∀ z, ∀ t ∈ J, ∀ t' ∈ J, F z t ≠ 0 → G₁ z t' ≠ 0 →
      Pinned C p q p' q' 1 X (path B data.field z) Z t t') :
    (∫⁻ z, (∫⁻ t in J, F z t) * (∫⁻ t' in J, G₁ z t')) ≤
      ENNReal.ofReal (kernelFactor (2*C)) * peak J b (scale R p q p' q') X Z := by
  simpa only [mul_one] using path_bound rg (base_scale cut rg pay) cp mF mG mj sub top use₁ cut.pos

/-- §3.20, l:improvedtwo. The smaller speed is on the second edge.
The two times may be interchanged. The bound already includes the enlargement to B₃. -/
theorem lemma_3_28_improvedtwo (pay : β ≤ p'*q') (smaller : q' ≤ q)
    (use₁ : ∀ z, ∀ t ∈ J, ∀ t' ∈ J, F z t ≠ 0 → G₁ z t' ≠ 0 →
      Pinned C p q p' q' q' X (path B data.field z) Z t t') :
    (∫⁻ z, (∫⁻ t in J, F z t) * (∫⁻ t' in J, G₁ z t')) ≤
      ENNReal.ofReal (kernelFactor (2*C)*min q q') * peak J b (sharp R p p') X Z := by
  rw [min_eq_right smaller]
  exact path_bound rg (speed_scale cut rg pay smaller) cp mF mG mj sub top use₁ cut.pos

lemma before_enlarging (pay : β ≤ p'*q') (smaller : q' ≤ q)
    (use₁ : ∀ z, ∀ t ∈ J, ∀ t' ∈ J, F z t ≠ 0 → G₁ z t' ≠ 0 →
      Pinned C p q p' q' q' X (path B data.field z) Z t t') :
    (∫⁻ z, (∫⁻ t in J, F z t) * (∫⁻ t' in J, G₁ z t')) ≤
      ENNReal.ofReal (kernelFactor (2*C)*min q q') * peak J b (max p p') X Z := by
  have z : Cutoffs b β 0 := ⟨cut.pos,cut.mid,cut.small,by rw [mul_zero];exact sq_nonneg _⟩
  have w := lemma_3_28_improvedtwo z rg cp mF mG mj sub top pay smaller use₁
  rwa [sharp,max_eq_right (rg.rad.le.trans (le_max_left ..))] at w

end
end NewtonI.TwoChords
