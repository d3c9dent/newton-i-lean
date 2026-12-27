import CoulombR3.Section3.ConfirmPlan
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

/-- Each test has its own retained time. The same true paths certify
them all, including the pairs without a direct test. -/
structure Evidence (l : Level n K μ C) (G : SimpleGraph V) (S : Finset V)
    (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ)
    (P : GroupSystem n) (O : Set (Fin n)) (o : Option (LocalEdge P))
    (a : V → Fin n) (Y : V → ℝ → PhasePoint) : Prop where
  kernel : PairKernel r B U P A K μ C O o
  inject : Injective a
  inside : ∀ x, a x ∈ O
  away : ∀ x ∈ S, ∀ g, o = some g → a x ≠ g.left ∧ a x ≠ g.right
  test : ∀ x y, G.Adj x y → ∃ e : LocalEdge P,
    VelocityTest.name e = s(a x,a y) ∧ some e ≠ o
  regime : l.direct = true → ranges B A o
  paths : ∀ x, Admit B P μ (a x) (Y x)

def Binned (M : TwoChords.Model V) (G : SimpleGraph V) (P : GroupSystem n)
    (a : V → Fin n) (K : ℝ) :=
  ∀ x y, G.Adj x y → Residence.Test P (a x) (a y) K (M.p s(x,y)) (M.q s(x,y))

def Covers (B : ExtendedBackground) (P : GroupSystem n) (M : TwoChords.Model V)
    (G : SimpleGraph V) (S : Finset V) (Y : V → ℝ → PhasePoint) :=
  ∀ s ∈ Icc (-B.Tbar) P.t₁, s ∈ M.window B G S Y

def AllCovers (B : ExtendedBackground) (P : GroupSystem n) (M : TwoChords.Model V)
    (G : SimpleGraph V) (Y : V → ℝ → PhasePoint) :=
  ∀ s ∈ Icc (-B.Tbar) P.t₁, s ∈ M.strict B G Y

structure Fixed (l : Level n K μ C) (P : GroupSystem n) (S : Finset V)
    (o : Option (LocalEdge P)) (a : V → Fin n) : Prop where
  law : ∀ x ∉ S, ∀ y ∉ S, x ≠ y →
    ∃ g, o = some g ∧ ∃ Q : ℝ, 0 < Q ∧ g.initialScale ≤ Q ∧ Q ≤ 2*g.initialScale ∧
      C/Q ≤ l.fixed ∧ VelocityTest.name g = s(a x,a y)

namespace Evidence
variable (h : Evidence l G S r B U A P O o a Y)
    (m : Binned (l.model w) G P a K)
include h m
lemma valid : l.valid G S w := by
  constructor
  · intro x y u v d b ne
    obtain ⟨e₀,id,ex⟩ := h.test x u d
    obtain ⟨f₀,id',ex'⟩ := h.test x v b
    exact h.kernel.adjacent (h.inside x) (h.inside u) (h.inside v)
      id ex (m x u d) id' ex' (m x v b) (h.inject.ne ne) (h.away x y)
  intro g x y d
  obtain ⟨e,id,ex⟩ := h.test x y d
  exact (h.kernel.direct (h.inside _) (h.inside _) id ex (.inl (h.regime g))
    (m x y d) (h.paths x) (h.paths y) P.t₁ le_rfl).1

end Evidence
end Paper

end
end CoulombR3.Section3.TwoChords
