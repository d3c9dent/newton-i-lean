import CoulombR3.Section3.CoarseExterior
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

variable (panel : Panel w B U M ε d Z D A C k b n data)
  {anchor : (Ed q → RoughPin) → ℝ} {a : Ed q → RoughPin} {z₂ : Phases (Ed q) × PhasePoint}
  {E₁ : Set (Config (Ed q))}

variable {J : H.coe.Subgraph} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

variable {s₁ : ℝ} {fixed : {v // ¬outside J v} → RoughPin} {pins : Subtype (outside J) → RoughPin}
    {z₄ : PhasePoint}

variable {G₁ : Set (Subtype (outside J) → RoughPin)}

def HasOutside (J : H.coe.Subgraph) (B : ExtendedBackground) (A d : ℝ)
    (P : GroupSystem n) (o : Orientation q) (v : Times q) :=
  ∃ (tree : q.tree.IsTree) (u z : H.verts), One B A d P o v tree u z ∧ s(u,z) ∉ J.edgeSet

def Conditional (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A : ℝ) (k b : ℕ) (ξ : J.verts) (cut : Option (Sym2 J.verts))
    (tree : q.tree.IsTree) (o : Orientation q) (x : H.verts)
    (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) (z : PhasePoint) (s : ℝ)
    (a : Ed q → RoughPin) (E : Set (Subtype (outside J) → RoughPin)) :=
  ∀ u ∈ E, ∃ e : Evidence w B U M ε d Z D A k b (.specified J ξ cut)
    o x F₀ use (attach tree x J o a u) z s, HasOutside J B A d e.system o
      (observedTimes (attach tree x J o a u))

abbrev OuterList (tree : q.tree.IsTree) (J : H.coe.Subgraph) (x : H.verts) :=
  {i : SingleList q // s(i.val.2.1,i.val.2.2) ∉ J.edgeSet ∧ Stable J x i.val.1 ∧
    (solo tree x i.val.1 (outside J) i.val.2.1 i.val.2.2).sound}

def outsideBoard (l : OuterList tree J x) :=
  solo tree x l.val.val.1 (outside J) l.val.val.2.1 l.val.val.2.2

def fixedBoard (w : Coordinates.Range) (B : ExtendedBackground) (L : RoughSpatialField)
    (C : ℝ) (l : OuterList tree J x) (z : PhasePoint) (s : ℝ) (a : Ed q → RoughPin) :=
  let f := interiorPins tree x J a
  let j := outsideBoard l
  roughPinSection (outside J) f
    (j.event w B C L (image39 B L j (receive (outside J) f 0) s z))

include panel in
theorem Panel.freeze (r : x ∈ J.verts) (away : Away o x)
    (cond : Conditional w B U M ε d Z D A k b ξ cut tree o x F₀ use z₄ s₁ a G₁) :
    G₁ ⊆ ⋃ i : OuterList tree J x, fixedBoard w B data.field C i z₄ s₁ a := by
  intro u t
  obtain ⟨e,_,v,z,l,m⟩ := cond u t
  obtain ⟨σ,h⟩ := e.mark
  let j := solo tree x σ (outside J) v z
  have y := l.live h x (outside J) (e.held.short_out l.1 l.2.1 m)
  have st : Stable J x σ := fun _ q => e.frozen panel r h q
  have s : j.sound := e.ready panel j y (fun _ _ h => h.2)
  let i : OuterList tree J x := ⟨⟨(σ,v,z),l.1,l.2.1⟩,m,st,s⟩
  let f := interiorPins tree x J a
  refine mem_iUnion.mpr ⟨i,?_⟩
  change receive (outside J) f u ∈ j.event w B C data.field
    (image39 B data.field j (receive (outside J) f 0) s₁ z₄)
  rw [←fixed_image B data.field j st f u]
  exact e.lies panel away j y (fixed_fit o _ z₄) (fixed_zero tree r a u)

include panel in
lemma Panel.fixed_bill (r : x ∈ J.verts) (t : Held tree J)
    (l : OuterList tree J x) (law : BranchLaw w B A x μ)
    (z : PhasePoint) (s : ℝ) (a : Ed q → RoughPin) :
    Measure.pi (fun y : Subtype (outside J) => μ y)
      (fixedBoard w B data.field C l z s a) ≤ cost39 w B A q 1 :=
  panel.paid.single tree x l.val.val.1 (outside J) _ _ (t.closed r)
    (t.usable_out r l.val.property.1 l.val.property.2 l.property.1)
    l.property.2.2 μ law _ _

end
end CoulombR3.Section3.TreeVolume
