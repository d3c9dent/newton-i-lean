import CoulombR3.Section3.CoarseFrozen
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

def interiorPins (tree : q.tree.IsTree) (x : H.verts) (J : H.coe.Subgraph)
    (a : Ed q → RoughPin) (y : {v // ¬ outside J v}) :=
  if h : y.val = x then (0 : RoughPin) else a (incoming tree x ⟨y.val,h⟩)

def attach (tree : q.tree.IsTree) (x : H.verts) (J : H.coe.Subgraph)
    (o : Orientation q) (a : Ed q → RoughPin) (u : Subtype (outside J) → RoughPin) :=
  pinArray o (receive (outside J) (interiorPins tree x J a) u)

lemma fixed_zero (tree : q.tree.IsTree) (r : x ∈ J.verts) (a : Ed q → RoughPin)
    (u : Subtype (outside J) → RoughPin) :
    receive (outside J) (interiorPins tree x J a) u x = 0 := by
  let y : {v // ¬ outside J v} := ⟨x,not_not.mpr r⟩
  exact ((receive_at _ _ _).2 y).trans (by simp [y,interiorPins])

lemma fixed_value (tree : q.tree.IsTree) (away : Away o x) (a : Ed q → RoughPin)
    (u : Subtype (outside J) → RoughPin) (j : Ed q) (m : o.child j ∈ J.verts) :
    attach tree x J o a u j = a j := by
  let y : {v // ¬ outside J v} := ⟨o.child j,not_not.mpr m⟩
  have t := (receive_at _ (interiorPins tree x J a) u).2 y
  apply t.trans
  rw [interiorPins,dite_eq_right (show y.val ≠ x from away.ne j)]
  exact congrArg a ((index tree away).symm_apply_apply j)

lemma free_value (tree : q.tree.IsTree) (away : Away o x) (r : x ∈ J.verts)
    (a : Ed q → RoughPin) (u : Subtype (outside J) → RoughPin) (y : Subtype (outside J)) :
    attach tree x J o a u (freeEdge tree x r y) = u y := by
  unfold attach pinArray freeEdge
  rw [(away.endpoints tree _).1]
  exact (receive_at _ _ u).1 y

lemma internal_iff (h : Held tree J) (away : Away o x) (r : x ∈ J.verts) (j : Ed q) :
    j.val ∈ J.edgeSet ↔ o.child j ∈ J.verts := by
  rw [o.names]
  have e := j.property
  rw [o.names] at e
  constructor
  · exact fun v => J.edge_vert (show J.Adj _ _ from v)
  intro m
  have a := h.parent r m (down_pos tree (away.ne j))
  rw [away.parent tree] at a
  exact h.internal m a e

lemma free_range (h : Held tree J) (away : Away o x) (r : x ∈ J.verts) :
    Set.range (freeEdge tree x r) = {j | j.val ∉ J.edgeSet} := by
  ext j
  simp only [Set.mem_range,mem_ofPred_eq,internal_iff h away r]
  constructor
  · rintro ⟨y,rfl⟩
    unfold freeEdge
    rw [(away.endpoints tree _).1]
    exact y.property
  intro v
  exact ⟨⟨o.child j,v⟩,(index tree away).symm_apply_apply j⟩

def exteriorFee (w : Coordinates.Range) (B : ExtendedBackground)
    (U : Pins.Calibration) (A : ℝ) (m : Mode H) (tree : q.tree.IsTree)
    (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) (r : x ∈ J.verts) :=
  Measure.pi (fun y : Subtype (outside J) => laws w B U A q m F₀ use (freeEdge tree x r y))

end
end CoulombR3.Section3.TreeVolume
