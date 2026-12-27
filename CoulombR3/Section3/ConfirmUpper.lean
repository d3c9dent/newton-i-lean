import CoulombR3.Section3.ConfirmAtTree
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 450000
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


variable {mode : Bool}

lemma travelFam (n : ℕ) (r : Coordinates.Range) (B : ExtendedBackground)
    (U : Pins.Calibration) (L : RoughSpatialField) (mode : Bool) :
    Model.Family (g.travel r B U L n mode) := by
  intro i
  exact g.walk_m B L (Frame.moves _ _ _ ((g.launch_m mode).comp measurable_fst)
    measurable_fst.snd.fst) (g.bundle_m.comp measurable_fst) i measurable_snd

def upper (l : Level n K μ C) (r : Coordinates.Range) (B : ExtendedBackground)
    (U : Pins.Calibration) (L : RoughSpatialField) (mode : Bool)
    (ρ₁ : Others g.slot → RoughPin → ℝ≥0∞) (α : ℝ≥0∞) (y : Input g.slot) :=
  excess (deposit ρ₁ y.2.2) (α * ∫⁻ q, l.highPoint G (sites g)
    (g.travel r B U L n mode y) B (h₃.allTimes (clocks y.2.2) q))

lemma upper_m (m : ∀ i, Measurable (ρ₁ i)) :
    Measurable (upper g h₃ l r B U L mode ρ₁ α) := by
  let f := fun p : (Input g.slot) × (Fin 2 → ℝ) => l.highPoint G (sites g)
    (g.travel r B U L n mode p.1) B (h₃.allTimes (clocks p.1.2.2) p.2)
  have hf : Measurable f := high_borel (G:=G) (S:=sites g) (l:=l) (B:=B)
    ((travelFam g n r B U L mode).comp measurable_fst)
    (h₃.allTimes_m.comp ((clocks_m.comp measurable_fst.snd.snd).prodMk measurable_snd))
  have mk : Measurable (fun p : Input g.slot => deposit ρ₁ p.2.2) :=
    (measurable_tensor m).comp measurable_snd.snd
  exact excess_m mk ((measurable_const (a:=α)).mul hf.lintegral_prod_right')

theorem upper_cost (m : ∀ i, Measurable (ρ₁ i)) (fin : ∀ i y, ρ₁ i y ≠ ⊤)
    (b₁ : Rooted G (sites g) 2) (b₂ : (live G (sites g)).card ≤ 2)
    (b₃ : (sites g).card ≤ k) (data : RoughFieldData B.Tbar B.T)
    (j : RoughPin) (x : Anchor.Pair) :
    (∫⁻ p, upper g h₃ l r B U data.field mode ρ₁ α (j,x,p) ∂Measure.pi (pinLaw ρ₁)) ≤
      α * (Fintype.card (Grid n V) * l.highCap B k) := by
  let s := g.launch mode (j,x,0)
  let X₁ := follow B n (sourceCap B r U) s x
  have p : Continuous (fun t : ℝ => ((s,x),t)) := continuous_const.prodMk continuous_id
  have cp := (follow_cont B n (sourceCap B r U)).comp p
  have c : Continuous X₁ := cp
  let A₁ := frozen g data c
  let f (z) := l.highPoint G (sites g) (A₁.lines z) B
  have fm : Measurable (uncurry f) := high_borel (G:=G) (S:=sites g) (l:=l) (B:=B) ((Model.family A₁).comp measurable_fst) measurable_snd
  exact (leftCost g h₃ data c j m fin fm α).trans
    (mul_le_mul' le_rfl (l.high_bound (L₁:=A₁) b₁ (frozen_free g data c) b₂ b₃ 0))

end Paper

end
end CoulombR3.Section3.TwoChords
