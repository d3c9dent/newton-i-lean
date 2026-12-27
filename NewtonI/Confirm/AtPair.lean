-- Adapted from CoulombR3/Section3/ConfirmAtPair.lean for Newton prefixes.
import NewtonI.Confirm.Charge
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} [NewtonI.Spread.Short B] {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open FirstEquality
open CoulombR3.Section3.TwoChords.CoreGraph
open CoulombR3.Section3.Lag (box box_mem box_m)
open NewtonI.Lag
open CoulombR3.Section3.Spread
open NewtonI.TwoChords.Residence
open CoulombR3.Section3.TwoChords.Residence (base thick thin)
open CoulombR3.Section3.TwoChords.Paper (speed speed_pos speed_top Slots)
open NewtonI.Timing
open NewtonI.Physical (Trial)


variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {n k : ℕ} {τ : Sym2 V → ℝ} {p q Q r₀ R C K b t s d μ : ℝ}
    {A : Cover.Family} {P : Trial A}
    {L₁ : TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level n K μ C} {O : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}
    {a : V → Fin A.n} {w : Grid n V} {M : TwoChords.Model V}

variable {I W₀ D₀ : Type} [Fintype I]

variable {h : Slots G I} {α₀ β₀ : I → ℝ≥0∞} {t₀ : I → ℝ}

open NewtonI.Anchor
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
open CoulombR3.Section3.TwoChords.Paper (rows reversed deposit excess excess_m excess_mul excess_le clocks clocks_m split_left stitch)
open NewtonI.Spread (Layout)
variable {g : Frame D I} {X₀ : ℝ → NewtonI.Anchor.Pair}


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
    (B : Coarse.Kit) (L : RoughSpatialField) (X₀ : ℝ → NewtonI.Anchor.Pair)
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
  have order : (∫⁻ t, Model.mass (sites g) (fun z => h₃.pair F₀ z t) 0) =
      Model.mass (sites g) (fun z => Model.timeMass G.edgeFinset (F₀ z)) 0 := h₃.change_order f (sites g)
  rw [split_left u fin a,← order,← lintegral_const_mul _ (high_time h₃ f _)]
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
end NewtonI.TwoChords

