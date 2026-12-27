import CoulombR3.Section3.CoordinatesLock
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

open Replay CoulombR3.Section3.Coordinates.Tree Reduction.Blocks
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}

structure Order (H : Full n) where
  π : Plan H.verts
  R : SimpleGraph H.verts
  z : H.verts → H.verts

namespace Order
variable (c : Order H)

def forest := c.π.tree H.coe
def blank := gauge c.forest c.R c.z (fun _ => 0) (fun _ => 0)
def moves := c.π.outside ++ c.π.inside
def anchors (t : Pins.Times n) (r₀ : H.verts → ℝ) := setRoot c.blank c.R c.moves t r₀
def paths : Set (Sym2 (Fin n)) :=
  {e | ∃ X, Move.group X ∈ c.moves ∧ ∃ j ∈ X, ∃ E, loopSet H.coe E ∧ j ∈ E ∧
    spine c.forest E j ∧ ∃ f ∈ E, f ≠ j ∧ embedEdge H f = e}

def scene (i : ℕ) (t : Pins.Times n) (r₀ : H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) : Scene H :=
  ⟨⟨i,∅,fun _ => univ,c.paths⟩,t,c.π,c.R,c.z,c.anchors t r₀,U,Y⟩

structure Sound (w : Range) : Prop where
  ac : c.forest.IsAcyclic
  assign : Assignment c.forest c.z
  sub : c.R ≤ c.forest
  mt : Matching c.R
  drop : Omitted H c.R c.π (2*w.g:ℕ) w.J

structure Written (q : Rates H.verts) : Prop where
  outer : Manual c.blank c.R q c.π.core 0 c.π.outside c.π.outside.length
  inner : Manual c.blank c.R q ∅ c.π.outside.length c.π.inside c.π.count

variable {c} {q : Rates H.verts}
lemma Written.full (a : c.Written q) :
    Manual c.blank c.R q ∅ 0 c.moves c.π.count :=
  (a.outer.trim (Z':=covered c.π.inside ∪ ∅) (by
    rw [Finset.union_empty]; exact Finset.subset_union_right)).append a.inner

lemma Sound.blank (s : c.Sound w) :
    Basis c.blank c.forest c.R c.z (fun _ => 0) (fun _ => 0) :=
  basis s.ac s.assign s.sub s.mt _ _

lemma timed (c : Order H) {l : List (Move H.verts)} (le : ∀ u ∈ l, u ∈ c.moves) :
    Timed H c.forest l c.paths := by
  intro X m e h E loop ne p f y d
  exact ⟨X,le _ m,e,h,E,loop,ne,p,f,y,d,rfl⟩

theorem Written.legal (a : c.Written q) (s : c.Sound w)
    (i : ℕ) (t : Pins.Times n) (r₀ : H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) :
    let x := c.scene i t r₀ U Y
    x.Legal w ∧ Ledger x.L c.R c.π q := by
  intro x
  have b : Basis x.L c.forest c.R c.z t (setRoot c.blank c.R c.moves t r₀) :=
    basis s.ac s.assign s.sub s.mt _ _
  have same : x.L.parent = c.blank.parent := rfl
  have l := a.full.agree same b
  exact ⟨⟨s.ac,s.assign,s.sub,s.mt,s.drop,fun e g m => l e g (List.mem_append_left _ m),
    fun e g m => l e g (List.mem_append_right _ m),
    timed c (fun _ m => List.mem_append_left _ m),timed c (fun _ m => List.mem_append_right _ m)⟩,
    a.outer.book same b.rooted,a.inner.book same b.rooted⟩

theorem Written.range (a : c.Written q) (s : c.Sound w) {τ : ℝ} (h : 0 ≤ τ)
    (e : ∀ j ∈ H.edgeSet, t j ≤ τ) (root : ∀ v, c.z v = v → r₀ v ∈ Icc 0 τ)
    (v : H.verts) (hv : c.z v = v) : c.anchors t r₀ v ∈ Icc 0 τ := by
  unfold anchors setRoot
  cases eq : lock c.blank c.R c.moves v with
  | none => exact root v hv
  | some j =>
    obtain ⟨x,y,rfl,z⟩ := a.full.edge eq
    have adj : H.Adj x y := deleteEdges_le _ (s.blank.adj z)
    exact ⟨le_max_right ..,max_le (e s(x.val,y.val) adj) h⟩

end Order

end Range

end
end CoulombR3.Section3.Coordinates
