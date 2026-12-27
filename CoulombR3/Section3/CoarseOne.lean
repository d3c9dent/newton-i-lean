import CoulombR3.Section3.CoarseFull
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

variable {z₄ : PhasePoint} {s : ℝ}
    (e : Evidence w B U M ε d Z D A k b m o x F₀ use a z₄ s)

def One (B : ExtendedBackground) (A d : ℝ) (P : GroupSystem n) (o : Orientation q)
    (v : Times q) (tree : q.tree.IsTree) (u z : H.verts) :=
  H.coe.Adj u z ∧ ¬ q.tree.Adj u z ∧ Seen B A P u z ∧
    (q.tree.dist u z < 8 → TestedPath B P A d o tree v u z)

def HasOne (B : ExtendedBackground) (A d : ℝ) (P : GroupSystem n) (o : Orientation q)
    (v : Times q) :=
  ∃ (tree : q.tree.IsTree) (u z : H.verts), One B A d P o v tree u z

def Restriction (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A : ℝ) (k b : ℕ) (m : Mode H) (o : Orientation q) (x : H.verts)
    (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) (anchor : (Ed q → RoughPin) → ℝ)
    (E : Set (Config (Ed q))) (ask : GroupSystem n → Times q → Prop) :=
  ∀ a z, (a,z) ∈ E →
    ∃ e : Evidence w B U M ε d Z D A k b m o x F₀ use a z (anchor a),
      ask e.system (observedTimes a)

abbrev SingleList (q : Branch H) :=
  {i : Finset (Ed q) × H.verts × H.verts //
    H.coe.Adj i.2.1 i.2.2 ∧ ¬q.tree.Adj i.2.1 i.2.2}

lemma single_count (tree : q.tree.IsTree) (sub : q.tree ≤ H.coe) :
    Fintype.card (SingleList q) ≤ 8^H.edgeSet.ncard :=
  (Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun i : Finset (Ed q) × H.verts × H.verts =>
    H.coe.Adj i.2.1 i.2.2 ∧ ¬q.tree.Adj i.2.1 i.2.2))).trans (choices q tree sub).1

lemma One.live (t : One B A d P o v tree a₁ b₁) (h : Marked B P A o σ)
    (x : H.verts) (free : H.verts → Prop)
    (u : ¬Long tree free a₁ b₁ → q.tree.dist a₁ b₁ < 8) :
    (solo tree x σ free a₁ b₁).live B A d P o v := by
  refine ⟨h,?_⟩
  rintro a b ⟨rfl,rfl⟩
  exact ⟨t.1.ne,t.2.2.1,fun b => t.2.2.2 (u b.1)⟩

lemma active_edge (a : H.coe.Adj a₁ b₁) : 0 < H.edgeSet.ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr (show H.edgeSet.Nonempty from ⟨s(a₁.val,b₁.val),a⟩)

include panel in
theorem Panel.useone (away : Away o x) (mE : MeasurableSet E₁)
    (l : Restriction w B U M ε d Z D A k b m o x F₀ use anchor E₁ (HasOne B A d · o)) :
    raw39 w B U A q m F₀ use E₁ ≤
      charge39 w n H.edgeSet.ncard 1 (taxCount F₀ q use id) (unit39 w B A C) := by
  rcases E₁.eq_empty_or_nonempty with rfl|⟨⟨a,z⟩,h⟩
  · simp [raw39]
  obtain ⟨e,tree,u,y,t⟩ := l a z h
  let menu := fun i : SingleList q => solo tree x i.val.1 (except x) i.val.2.1 i.val.2.2
  have sub := e.earlier.span.2.1
  refine panel.full (anchor:=anchor) menu tree away (single_count tree sub)
    (active_edge t.1) sub mE ?_ (fun _ _ _ f => f.2) ?_
  · intro a z g
    obtain ⟨v,_,c,d,p⟩ := l a z g
    obtain ⟨σ,hσ⟩ := v.mark
    exact ⟨v,⟨(σ,c,d),p.1,p.2.1⟩,
      p.live hσ x (except x) (fun h => lt_of_not_ge ((long_away tree x c d).not.mp h))⟩
  intro i s μ law z
  exact panel.paid.unfixed tree x _ _ i.property.1.ne i.property.2 s law z

end
end CoulombR3.Section3.TreeVolume
