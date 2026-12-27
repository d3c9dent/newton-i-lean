import CoulombR3.Section3.ConfirmIntegral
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

variable {Z₁ : Ω → V → PhasePoint} {Y₁ : Ω → V → ℝ → PhasePoint} {τ₁ : Ω → Sym2 V → ℝ}

namespace Level
variable (l : Level n K μ C)
def fixedFee := ENNReal.ofReal (l.fixed / thin μ n)
def highCap (B : ExtendedBackground) (k : ℕ) :=
  4 * ENNReal.ofReal (Model.price B C)^k * ENNReal.ofReal l.loss * l.fixedFee^2
def lowCap (B : ExtendedBackground) (L : RoughSpatialField) (R d : ℝ) (k : ℕ) :=
  16 * Model.lowConst B L C R k * l.fixedFee * ENNReal.ofReal d⁻¹

theorem high_bound (r₁ : Rooted G S 2) (v : ∀ x ∈ S, L₁.view x = path B L₁.data.field)
    (live₁ : (live G S).card ≤ 2) (k₀ : S.card ≤ k) (Z : V → PhasePoint) :
    Model.mass S (fun z => Model.timeMass G.edgeFinset
      (l.highPoint G S (L₁.lines z) B)) Z ≤
      Fintype.card (Grid n V) * l.highCap B k := by
  let ρ := Measure.pi fun _ : S => (volume : Measure PhasePoint)
  let p (z : S → PhasePoint) := updateFinset Z S z
  let X := L₁.lines ∘ p
  have m : Model.Family X := (Model.family L₁).comp measurable_updateFinset
  refine grid_sum (l:=l) (G:=G) (S:=S) (E:=G.edgeFinset) ρ
    (fun w z τ => (l.model w).stamped G.edgeFinset
      ((l.model w).window B G S (X z)) (X z) τ) ?_ ?_
  · intro i
    exact stamps_high (m.comp measurable_fst) measurable_snd
  intro i h
  have u := Model.high_bound r₁ (l.ready h v) live₁ Z
  refine u.trans ?_
  change 4 * ENNReal.ofReal (Model.price B C)^S.card * ENNReal.ofReal l.loss * l.fixedFee^2 ≤ _
  unfold highCap
  have o := ENNReal.one_le_ofReal.mpr (Model.price_one B C)
  gcongr

theorem low_bound {c : G.Walk x x} (g : Twice G) (cy : c.IsCycle)
    (small : Fintype.card V ≤ k) (data : RoughFieldData B.Tbar B.T) (rn : 0 ≤ R) (pd : 0 < d) :
    (∫⁻ Z, Model.timeMass G.edgeFinset (l.lowPoint G c.edges.toFinset B data.field R d Z)) ≤
      Fintype.card (Grid n V)*l.lowCap B data.field R d k := by
  refine grid_sum (l:=l) (G:=G) (S:=Finset.univ) (E:=G.edgeFinset) volume
    (fun w => (l.model w).lowPoint B data.field G c.edges.toFinset R d) ?_ ?_
  · intro i
    exact stamps_low measurable_fst measurable_snd
  intro i h
  exact Model.low_bound (data:=data) g (l.ready h (fun _ _ => rfl)) small l.large (l.fit i)
    rn pd cy
end Level
end Paper

end
end CoulombR3.Section3.TwoChords
