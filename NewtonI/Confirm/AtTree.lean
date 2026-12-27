-- Adapted from CoulombR3/Section3/ConfirmAtTree.lean for Newton prefixes.
import NewtonI.Confirm.AtPair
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


variable (g₀ : NewtonI.Spread.Layout D I) (h₂ : Slots G (I ⊕ Fin 2))


lemma whole_time (m : Measurable (uncurry F₀)) :
    (∫⁻ t, ∫⁻ z, h₂.pair F₀ z t) =
      ∫⁻ z, Model.timeMass G.edgeFinset (F₀ z) :=
  (lintegral_lintegral_swap (h₂.pair_m m).aemeasurable (f:=h₂.pair F₀)).symm.trans
    (lintegral_congr fun _z => h₂.joined m.of_uncurry_left)

def wholeTest (ρ : I → RoughPin → ℝ≥0∞) (α : ℝ≥0∞) (B : Coarse.Kit)
    (L : RoughSpatialField) (F₀ : (V → PhasePoint) → (Sym2 V → ℝ) → ℝ≥0∞)
    (y : Config I) :=
  if inSpan B (clocks y.1) then
    excess (deposit ρ y.1) (α * h₂.pair F₀ (g₀.initial B L y) (clocks y.1)) else 0

lemma wholeTest_m (u : ∀ i, Measurable (ρ i)) (f : Measurable (uncurry F₀)) :
    Measurable (wholeTest g₀ h₂ ρ α B L F₀) :=
  Measurable.ite ((clocks_m.comp measurable_fst) (inSpan_m B))
    (excess_m ((measurable_tensor u).comp measurable_fst)
      (measurable_const.mul ((h₂.pair_m f).comp
        (g₀.initial_m.prodMk (clocks_m.comp measurable_fst))))) measurable_const

lemma whole_step (data : RoughFieldData B.Tbar B.T) (f : Measurable (uncurry F₀))
    (t : I → ℝ) :
    (∫⁻ z, chargePins ρ (wholeTest g₀ h₂ ρ α B data.field F₀) (TreeVolume.pack t z)
      ∂(volume.prod volume)) ≤ α * ∫⁻ z, h₂.pair F₀ z t := by
  by_cases b : inSpan B t
  · have a : Measurable (fun z => h₂.pair F₀ z t) :=
      (h₂.pair_m f).comp (measurable_id.prodMk measurable_const)
    have pk : Measurable (TreeVolume.pack t) :=
      pack_measurable.comp (measurable_const.prodMk measurable_id)
    let v := fun z => h₂.pair F₀ (g₀.initial B data.field (TreeVolume.pack t z)) t
    have mv : Measurable v := a.comp (g₀.initial_m.comp pk)
    refine le_trans (b := ∫⁻ z, α * v z ∂(volume.prod volume)) ?_ ?_
    · apply lintegral_mono
      intro z
      dsimp only [chargePins,wholeTest]
      rw [ite_eq_left (show inSpan B (clocks (TreeVolume.pack t z).1) from b)]
      exact excess_mul _ _
    rw [lintegral_const_mul _ mv,← (g₀.readout_mp data t).1.lintegral_comp mv]
    apply le_of_eq
    congr 1
    apply lintegral_congr
    intro z
    dsimp only [v]
    rw [NewtonI.Spread.Layout.restore g₀ data b]
  have c (z) : chargePins ρ (wholeTest g₀ h₂ ρ α B data.field F₀)
      (TreeVolume.pack t z) = 0 := by
    rw [chargePins,wholeTest,ite_eq_right (show ¬inSpan B (clocks (TreeVolume.pack t z).1) from b)]
    exact mul_zero _
  simp only [c,lintegral_zero]
  exact bot_le

theorem wholeCost (data : RoughFieldData B.Tbar B.T)
    (u : ∀ i, Measurable (ρ i)) (fin : ∀ i y, ρ i y ≠ ⊤)
    (f : Measurable (uncurry F₀)) (α : ℝ≥0∞) :
    integrate (pinLaw ρ) (wholeTest g₀ h₂ ρ α B data.field F₀) ≤
      α * ∫⁻ z, Model.timeMass G.edgeFinset (F₀ z) := by
  have k : Measurable fun t => ∫⁻ z, h₂.pair F₀ z t :=
    Measurable.lintegral_prod_right' ((h₂.pair_m f).comp (measurable_snd.prodMk measurable_fst))
  rw [TreeVolume.separate u fin (wholeTest_m g₀ h₂ u f),← whole_time h₂ f,← lintegral_const_mul _ k]
  exact lintegral_mono (whole_step g₀ h₂ data f)
end Paper

end
end NewtonI.TwoChords
