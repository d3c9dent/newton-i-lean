import CoulombR3.Section3.SeedTrajectory
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

variable {θ : ℝ} {D₁ : ℝ≥0∞} {r₁ : ℕ}
attribute [local irreducible] Coordinates.Range.g

variable {tree : q.tree.IsTree} {inside : x₀ ∈ J.verts}
    {C : ℝ} {L₀ : RoughSpatialField} {σ : Finset (Ed q)} {a₀ a₁ y₀ : H.verts}
    {data : RoughFieldData B.Tbar B.T}

variable {sub : (twig q J).IsTree} {root i₀ i₁ i₂ : J.verts} {G₁ : SimpleGraph J.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J.verts → RoughPin} {z₀ : PhasePoint}
open Kick

variable {x : J.verts}
def proper (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (tree : (twig q J).IsTree) (x : J.verts) (σ : SimpleGraph J.verts) (y : J.verts) :=
  {a : RoughPin | a.1 ∈ Kick.span B ∧ ‖a.2.2‖ ≤ extent w B ∧
    ((∃ z, roughChild (twig q J) tree x σ z y) → a ∈ admitted n B.Tbar B.T C)}

lemma proper_m (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (tree : (twig q J).IsTree) (x : J.verts) (σ : SimpleGraph J.verts) (y : J.verts) :
    MeasurableSet (proper w B C tree x σ y) := by
  have a : MeasurableSet {z : RoughPin | z.1 ∈ Kick.span B} :=
    measurableSet_Icc.preimage measurable_fst
  have b : MeasurableSet {z : RoughPin | ‖z.2.2‖ ≤ extent w B} :=
    measurableSet_le measurable_snd.snd.norm measurable_const
  by_cases h : ∃ z, roughChild (twig q J) tree x σ z y
  · simp only [proper,h,true_implies]
    exact a.inter (b.inter (admitted_m ..))
  simp only [proper,h,false_implies,and_true]
  exact a.inter b

structure Diagram (q : Branch H) (J : H.coe.Subgraph) (x : J.verts) where
  tree : (twig q J).IsTree
  marks : SimpleGraph J.verts
  ask : J.verts → J.verts → Prop
  short : J.verts → J.verts → Prop

namespace Diagram
variable (j : Diagram q J x)

def globalAt (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (L : RoughSpatialField) (z : PhasePoint) (p : J.verts → RoughPin) :=
  roughGlobal (twig q J) j.tree x L (drive B j.tree x j.marks) (Kick.zero B) (fun _ => z)
    (proper w B C j.tree x j.marks) (budget w B C) p

def contact (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (L : RoughSpatialField) (z : PhasePoint) (p : J.verts → RoughPin) (a b : J.verts) :=
  roughClose (twig q J) j.tree x L (drive B j.tree x j.marks) (Kick.zero B) (fun _ => z)
    (budget w B C * brush n) a b p ∧
    (j.short a b → p ∈ roughCycleTest (twig q J) j.tree x j.marks L
      (drive B j.tree x j.marks) (Kick.zero B) (fun _ => z) (proper w B C j.tree x j.marks)
      (fun _ => Kick.speed n) (budget w B C) (budget w B C * brush n) a b)

def event (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (L : RoughSpatialField) (z : PhasePoint) :=
  {p : J.verts → RoughPin | j.globalAt w B C L z p ∧
    ∀ a b, j.ask a b → j.contact w B C L z p a b}

end Diagram

def direct (sub : (twig q J).IsTree) (x : J.verts) (G : SimpleGraph J.verts)
    (a b : J.verts) : Diagram q J x :=
  ⟨sub,G,fun i j => i=a ∧ j=b,fun i j => (twig q J).dist i j < 8⟩

def qualified (sub : (twig q J).IsTree) (x : J.verts) (G : SimpleGraph J.verts)
    (a b : J.verts) :=
  a ≠ b ∧ ¬ (twig q J).Adj a b ∧ Matches G ∧
    ((twig q J).dist a b < 8 → roughOneHard (twig q J) sub x G s(a,b))

end
end CoulombR3.Section3.Specification
