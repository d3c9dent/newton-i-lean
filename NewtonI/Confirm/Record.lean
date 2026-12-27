-- Adapted from CoulombR3/Section3/ConfirmRecord.lean for Newton prefixes.
import NewtonI.Confirm.Plan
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
    {L₁ : NewtonI.TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level A.n K μ C} {O : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}
    {a : V → Fin A.n} {w : Grid A.n V} {M : NewtonI.TwoChords.Model V}

/-- Each test has its own retained time. The same true paths certify
them all, including the pairs without a direct test. -/
structure Evidence (l : Level A.n K μ C) (G : SimpleGraph V) (S : Finset V)
    (B : Coarse.Kit)
    (P : Trial A) (O : Set (Fin A.n)) (o : Option (Physical.Edge A.n))
    (a : V → Fin A.n) (Y : V → ℝ → PhasePoint) : Prop where
  kernel : PairKernel B P K μ C O o
  inject : Injective a
  inside : ∀ x, a x ∈ O
  away : ∀ x ∈ S, ∀ g, o = some g → a x ≠ g.l ∧ a x ≠ g.r
  test : ∀ x y, G.Adj x y → ∃ e : Physical.Edge A.n,
    key e = s(a x,a y) ∧ some e ≠ o
  regime : l.direct = true → first P o
  paths : ∀ x, Admit B P μ (a x) (Y x)

def Binned (M : NewtonI.TwoChords.Model V) (G : SimpleGraph V) (P : Trial A)
    (a : V → Fin A.n) (K : ℝ) :=
  ∀ x y, G.Adj x y → Residence.Test P (a x) (a y) K (M.p s(x,y)) (M.q s(x,y))

def Covers (B : Coarse.Kit) (P : Trial A) (M : NewtonI.TwoChords.Model V)
    (G : SimpleGraph V) (S : Finset V) (Y : V → ℝ → PhasePoint) :=
  ∀ s ∈ Icc (-B.Tbar) P.P.s, s ∈ M.window B G S Y

def AllCovers (B : Coarse.Kit) (P : Trial A) (M : NewtonI.TwoChords.Model V)
    (G : SimpleGraph V) (Y : V → ℝ → PhasePoint) :=
  ∀ s ∈ Icc (-B.Tbar) P.P.s, s ∈ M.strict B G Y

structure Fixed (l : Level A.n K μ C) (P : Trial A) (S : Finset V)
    (o : Option (Physical.Edge A.n)) (a : V → Fin A.n) : Prop where
  law : ∀ x ∉ S, ∀ y ∉ S, x ≠ y →
    ∃ g, o = some g ∧ ∃ Q : ℝ, 0 < Q ∧ P.G.Q g ≤ Q ∧ Q ≤ 2*P.G.Q g ∧
      C/Q ≤ l.fixed ∧ key g = s(a x,a y)

namespace Evidence
variable (h : Evidence l G S B P O o a Y)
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
    (m x y d) (h.paths x) (h.paths y) P.P.s le_rfl).1

end Evidence
end Paper

end
end NewtonI.TwoChords
