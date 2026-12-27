-- Adapted from CoulombR3/Section3/DoubleComplete.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoublePrefix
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

variable (hb : 0 < b)
def sumTwo (B : Coarse.Kit) (F G₁ : PhasePoint → ℝ → ℝ≥0∞) :=
  ∫⁻ z, (∫⁻ t in B.interval, F z t) * (∫⁻ t in B.interval, G₁ z t)

def Keeps (B : Coarse.Kit) (F G₁ : PhasePoint → ℝ → ℝ≥0∞) (X Z : ℝ → PhasePoint)
    (b δ : ℝ) (L₀ : ℝ≥0∞) :=
  ∀ z, ∀ t ∈ B.interval, F z t ≠ 0 ∨ G₁ z t ≠ 0 → peak (untilTime B t) b δ X Z ≤ L₀

lemma preserves (K₀ : Keeps B F G₁ X Z b δ L₀) :
    sumTwo B F G₁ = ∫⁻ z, (∫⁻ t in accepted B X Z b δ L₀, F z t) *
      (∫⁻ t in accepted B X Z b δ L₀, G₁ z t) := by
  have eq (z) (g : ℝ → ℝ≥0∞) (h : ∀ t, g t ≠ 0 → F z t ≠ 0 ∨ G₁ z t ≠ 0) :
      (∫⁻ t in B.interval, g t) = ∫⁻ t in accepted B X Z b δ L₀, g t := by
    rw [←lintegral_indicator (accepted_m ..),←lintegral_indicator
      (show MeasurableSet (B.interval) from measurableSet_Icc)]
    apply lintegral_congr
    intro t
    by_cases v : t ∈ B.interval
    · by_cases m : g t = 0
      · simp [indicator,m]
      rw [indicator_of_mem v,indicator_of_mem (show t ∈ accepted B X Z b δ L₀ from
        ⟨v,K₀ z t v (h t m)⟩)]
    rw [indicator_of_notMem v,indicator_of_notMem (show t ∉ accepted B X Z b δ L₀ from fun e => v e.1)]
  exact lintegral_congr fun z =>
    congrArg₂ (· * ·) (eq z _ (fun _ h => .inl h)) (eq z _ (fun _ h => .inr h))

include rg rad cp hb mF mG top in
lemma completed
    (travel : ∀ z, ∀ t ∈ B.interval, ∀ t' ∈ B.interval, F z t ≠ 0 → G₁ z t' ≠ 0 →
      Pinned C p q p' q' σ X (path B data.field z) Z t t')
    (K₀ : Keeps B F G₁ X Z b δ L₀) :
    sumTwo B F G₁ ≤ ENNReal.ofReal (kernelFactor (2*C)*γ)*L₀ := by
  rw [preserves K₀]
  exact (path_bound rg rad cp mF mG (accepted_m ..) inter_subset_left top
    (fun z t l t' d₀ => travel z t l.1 t' d₀.1) hb).trans
    (mul_le_mul' le_rfl (peak_cap inter_subset_left (fun _ h => h.2)))

end
end NewtonI.TwoChords
