import CoulombR3.Section3.ConfirmCharge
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


variable (g : Frame D I) (h₃ : Slots G (Others g.slot ⊕ Fin 2))
    {ρ₁ : Others g.slot → RoughPin → ℝ≥0∞}


lemma high_time (h₂ : Slots G (I ⊕ Fin 2)) (m : Measurable (uncurry F₀)) (S : Finset V) :
    Measurable fun t => Model.mass S (fun z => h₂.pair F₀ z t) 0 :=
  Measurable.lintegral_prod_right' ((h₂.pair_m m).comp
    ((measurable_updateFinset.comp measurable_snd).prodMk measurable_fst))

def leftTest (ρ₁ : Others g.slot → RoughPin → ℝ≥0∞) (α : ℝ≥0∞)
    (B : ExtendedBackground) (L : RoughSpatialField) (X₀ : ℝ → Anchor.Pair)
    (j : RoughPin) (F₀ : (V → PhasePoint) → (Sym2 V → ℝ) → ℝ≥0∞)
    (p : Others g.slot → RoughPin) :=
  excess (deposit ρ₁ p) (α * h₃.pair F₀
    (g.plant B L X₀ (merge g.slot j p)) (clocks p))

theorem leftCost (data : RoughFieldData B.Tbar B.T) (m : Continuous X₀)
    (j : RoughPin) (u : ∀ i, Measurable (ρ₁ i)) (fin : ∀ i y, ρ₁ i y ≠ ⊤)
    (f : Measurable (uncurry F₀)) (α : ℝ≥0∞) :
    (∫⁻ p, leftTest g h₃ ρ₁ α B data.field X₀ j F₀ p ∂Measure.pi (pinLaw ρ₁)) ≤
    α * Model.mass (sites g) (fun z => Model.timeMass G.edgeFinset (F₀ z)) 0 := by
  have v : Measurable (fun p => g.plant B data.field X₀ (merge g.slot j p)) :=
    Measurable.of_eval fun i => g.plant_m _ _ (fun _ t => m.measurable.comp t)
      (merge_m measurable_const measurable_id) i
  have a : Measurable (leftTest g h₃ ρ₁ α B data.field X₀ j F₀) :=
    excess_m (measurable_tensor u)
      (measurable_const.mul ((h₃.pair_m f).comp (v.prodMk clocks_m)))
  rw [split_left u fin a,← h₃.change_order f,← lintegral_const_mul _ (high_time h₃ f _)]
  apply lintegral_mono
  intro t
  have k : Measurable (fun z => h₃.pair F₀ z t) :=
    (h₃.pair_m f).comp (measurable_id.prodMk measurable_const)
  have q : Measurable (stitch t) := by unfold stitch;fun_prop
  dsimp only
  rw [← fixed_phases g data m j t k]
  refine (lintegral_mono (fun z => excess_mul (deposit ρ₁ (stitch t z))
    (α * h₃.pair F₀ (g.plant B data.field X₀ (merge g.slot j (stitch t z))) t))).trans_eq ?_
  exact lintegral_const_mul _ (k.comp (v.comp q))

end Paper

end
end CoulombR3.Section3.TwoChords
