import CoulombR3.Section3.VolumeRowMap
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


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

structure Orientation (q : Branch H) where
  child : Ed q → H.verts
  father : Ed q → H.verts
  names : ∀ e, e.val = s(child e,father e)

def Away (o : Orientation q) (x : H.verts) :=
  ∀ e, q.tree.dist x (o.father e) < q.tree.dist x (o.child e)

theorem orient (tree : q.tree.IsTree) (x : H.verts) :
    ∃ o : Orientation q, Away o x := by
  have one (e : Ed q) : ∃ y z : H.verts, e.val = s(y,z) ∧ q.tree.dist x z < q.tree.dist x y := by
    obtain ⟨e,h⟩ := e
    induction e using Sym2.inductionOn with
    | _ y z =>
      have a : q.tree.Adj y z := h
      have n := tree.isAcyclic.dist_ne_of_adj a (tree.connected x y)
      rcases n.lt_or_gt with r|r
      · exact ⟨z,y,Sym2.eq_swap,r⟩
      exact ⟨y,z,rfl,r⟩
  choose l r e a using one
  exact ⟨⟨l,r,e⟩,a⟩

def lost (q : Branch H) (e : Ed q) := e.val ∉ q.order.forest.edgeSet

namespace Rows
variable (r : Rows q x)

include r in
lemma surplus (s : q.order.Sound w) (e : Ed q) (l : lost q e) :
    ¬firm q x (r.row e) := by
  rintro (a|a)
  · exact r.row_ne e a
  obtain ⟨j,h⟩ := Option.ne_none_iff_exists'.mp a
  obtain ⟨f,b,c⟩ := r.link _ _ h
  obtain rfl := Option.some.inj ((r.lookup e).symm.trans b)
  exact l (c.symm ▸ (show s(r.row e,j) ∈ q.order.forest.edgeSet from (s.blank.adj h).symm))

lemma surj (s : q.order.Sound w) (e : Ed q) (l : lost q e) :
    ∃ u, r.bridge u = e := by
  let u : Extra q x := ⟨_,r.surplus s e l⟩
  have a : r.row (r.bridge u) = r.row e := r.at_bridge u
  exact ⟨u,Option.some.inj ((r.lookup _).symm.trans ((congrArg r.index a).trans (r.lookup e)))⟩

lemma flip (s : q.order.Sound w) (o : Orientation q) {e : Ed q}
    (m : e.val ∈ q.order.forest.edgeSet) :
    (r.row e = o.child e ∧ q.order.blank.parent (o.child e) = some (o.father e)) ∨
    (r.row e = o.father e ∧ q.order.blank.parent (o.father e) = some (o.child e)) := by
  obtain ⟨u,a,j⟩ := r.forest s m
  rcases Sym2.eq_iff.mp (j.symm.trans (o.names e)) with ⟨l,p⟩|⟨l,p⟩
  · exact .inl ⟨l,by rw [←l,←p]; exact a⟩
  exact .inr ⟨l,by rw [←l,←p]; exact a⟩
end Rows

end
end CoulombR3.Section3.TreeVolume
