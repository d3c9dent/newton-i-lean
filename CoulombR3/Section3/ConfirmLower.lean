import CoulombR3.Section3.ConfirmAtTree
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality
open PinMoment
open CoreGraph Lag Spread Residence


variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {n k : ℕ} {τ : Sym2 V → ℝ} {p q Q r₀ R C K A b t s d μ : ℝ}
    {r : Coordinates.Range} {U : Pins.Calibration} {P : GroupSystem n}
    {L₁ : TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level n K μ C} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {a : V → Fin n} {w : Grid n V} {M : TwoChords.Model V}

variable {I W₀ D₀ : Type} [Fintype I]

variable {h : Slots G I} {α₀ β₀ : I → ℝ≥0∞} {t₀ : I → ℝ}

open Anchor
variable {g : Frame D I} {X₀ : ℝ → Anchor.Pair}


variable {J : Type} [Fintype J] {h₂ : Slots G (I ⊕ Fin 2)}
    {ρ : I → RoughPin → ℝ≥0∞} {u₀ : I → ℝ} {p₀ : I → RoughPin}
    {F₀ : (V → PhasePoint) → (Sym2 V → ℝ) → ℝ≥0∞}


variable (g₀ : Layout D I) (h₂ : Slots G (I ⊕ Fin 2))


def lower (l : Level n K μ C) (E : Finset (Sym2 V)) (B : ExtendedBackground)
    (L : RoughSpatialField) (R d : ℝ) (ρ : I → RoughPin → ℝ≥0∞) (α : ℝ≥0∞) :=
  wholeTest g₀ h₂ ρ α B L (l.lowPoint G E B L R d)

lemma lower_m (m : ∀ i, Measurable (ρ i)) : Measurable (lower g₀ h₂ l E B L R d ρ α) :=
  wholeTest_m g₀ h₂ m (low_borel measurable_fst measurable_snd)

theorem lower_cost {c : G.Walk x x}
    (m : ∀ i, Measurable (ρ i)) (fin : ∀ i y, ρ i y ≠ ⊤)
    (g : Twice G) (cy : c.IsCycle) (small : Fintype.card V ≤ k)
    (data : RoughFieldData B.Tbar B.T) (rn : 0 ≤ R) (pd : 0 < d) :
    integrate (pinLaw ρ) (lower g₀ h₂ l c.edges.toFinset B data.field R d ρ α) ≤
      α * (Fintype.card (Grid n V)*l.lowCap B data.field R d k) := by
  have fm : Measurable (uncurry (l.lowPoint G c.edges.toFinset B data.field R d)) :=
    low_borel measurable_fst measurable_snd
  exact (wholeCost g₀ h₂ data m fin fm α).trans
    (mul_le_mul' le_rfl (l.low_bound g cy small data rn pd))

end Paper

end
end CoulombR3.Section3.TwoChords
