import CoulombR3.Section3.CoarseLaw
import CoulombR3.Section2.RoughEdges
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} {cp : 1 ≤ C}

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}

def Long (tree : q.tree.IsTree) (free : H.verts → Prop) (a b : H.verts) :=
  8 ≤ (treePath q.tree tree a b).edges.countP (roughExteriorEdge free)

def cutOK (tree : q.tree.IsTree) (x : H.verts) (free : H.verts → Prop) :=
  ∀ y, ¬ free y → ∀ b ∈ (treePath q.tree tree x y).support, ¬ free b

def usable (tree : q.tree.IsTree) (x : H.verts) (free : H.verts → Prop) (a b : H.verts) :=
  a ≠ b ∧ ¬ q.tree.Adj a b ∧
    (Long tree free a b ∨ ∀ y, roughPathPin q.tree tree x s(a,b) y → free y)

def solo (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (free : H.verts → Prop) (a b : H.verts) : Board q x :=
  ⟨tree,σ,fun i j => i=a ∧ j=b,fun i j =>
    ¬ Long tree free i j ∧ chordCycleLen q.tree s(i,j) ≤ 300⟩

def crowd (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (J : Finset (Sym2 H.verts)) : Board q x :=
  ⟨tree,σ,fun i j => s(i,j) ∈ J,fun i j => chordCycleLen q.tree s(i,j) ≤ 300⟩

def cost39 (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (q : Branch H) (r : ℕ) :=
  roughEdgeCost (ceiling w B A) ^ q.tree.edgeFinset.card *
    ENNReal.ofReal ((n:ℝ) ^ (-roughD0 * r))

def Packed (tree : q.tree.IsTree) (r M₀ : ℕ) (J : Finset (Sym2 H.verts)) :=
  0 < r ∧ packK (2*r) M₀ ≤ J.card ∧ ∃ P : SimpleGraph H.verts, FanPathBound P M₀ ∧
    ∀ e ∈ J, IsPresentChord q.tree tree P e

structure Ticket (w : Coordinates.Range) (B : ExtendedBackground) (A C : ℝ)
    (L : RoughSpatialField) (n : ℕ) : Prop where
  single : ∀ {H : Full n} {q : Branch H} (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
      (free : H.verts → Prop) [DecidablePred free] (a b : H.verts),
      cutOK tree x free → usable tree x free a b → (solo tree x σ free a b).sound →
      ∀ (μ : H.verts → Measure RoughPin), BranchLaw w B A x μ → ∀ z : PhasePoint,
      ∀ fixed : {y // ¬free y} → RoughPin,
      Measure.pi (fun y : Subtype free => μ y) (roughPinSection free fixed
        ((solo tree x σ free a b).event w B C L z)) ≤ cost39 w B A q 1
  many : ∀ {H : Full n} {q : Branch H} (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
      {r M₀ : ℕ} (J : Finset (Sym2 H.verts)), Packed tree r M₀ J → (crowd tree x σ J).sound →
      ∀ (μ : H.verts → Measure RoughPin), BranchLaw w B A x μ → ∀ z : PhasePoint,
      Measure.pi μ ((crowd tree x σ J).event w B C L z) ≤ cost39 w B A q r

end
end CoulombR3.Section3.TreeVolume
