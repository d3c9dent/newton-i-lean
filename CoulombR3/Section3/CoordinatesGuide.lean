import CoulombR3.Section3.CoordinatesExport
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


open SimpleGraph Reduction.Blocks Layout
namespace Replay
variable {V : Set (Fin n)} {M : SimpleGraph V} {L : Layout V}
  {W : Type} [Fintype W] {D R : SimpleGraph W} {f : W → V} {d : V → ℕ}
  {o : Option R.ConnectedComponent} {S J B : Finset (Live D R)} {e g : Live D R}
  {v w : R.ConnectedComponent} {x y : W}
attribute [local instance high] liveEq

variable {q : Rates V} {Z : Finset (Sym2 V)} {i j k : ℕ} {l m : List (Move V)}
    {μ : Sym2 W → ℝ} {P : Record D R}

/-- A common remaining edge enters y from the root block of x.
No later removal uses that root block. -/
def Guide (L : Layout V) (M : SimpleGraph V) (Z : Finset (Sym2 V)) (e g : Sym2 V) :=
  ∃ x y, s(x,y) = g ∧ L.parent y = some x ∧ ¬ M.Reachable x y ∧
      (∀ u v, M.Reachable x u → L.parent u = some v → M.Reachable x v) ∧
      (∃ u ∈ e, M.Reachable x u) ∧ ∀ w ∈ Z, ∀ u ∈ w, ¬ M.Reachable x u

lemma Flow.root (c : Chart M f R o) (a : Flow L f o S)
    (l : Leaf left right o S (R.connectedComponentMk x) e)
    (ne : R.connectedComponentMk x ≠ v) (enter : Enter L f v e)
    (u p) (m : M.Reachable (f x) u) (b : L.parent u = some p) :
    M.Reachable (f x) p := by
  obtain ⟨y,rfl,ry⟩ := c.lift m
  have cy := ConnectedComponent.sound ry
  have h : Awake o S (R.connectedComponentMk y) := cy ▸ .inr ⟨e,l.2.1,l.2.2.1⟩
  obtain ⟨z,rfl,r|⟨_,g,hg,eq⟩⟩ := a y p h b
  · exact c.inside (ry.trans r) l.1
  have hit := contact (Sym2.eq_swap.trans eq)
  have same : g = e := by
    by_contra t
    exact no_leaf l (.inr ⟨g,Finset.mem_erase.mpr ⟨t,hg⟩,cy.symm ▸ hit⟩)
  subst g
  exact (ne (cy.trans (enter z y eq b))).elim

lemma guide (c : Chart M f R o) (a : Flow L f o S) (ord : L.Earlier d)
    (ne : left e ≠ right e)
    (_l : Leaf left right o S (left e) g) (r : Leaf left right o S (right e) g)
    (rd : Read L f (left e) g) (no : ¬Awake o J (right e)) (sup : Supported f o J Z) :
    Guide L M Z (across f e) (across f g) := by
  obtain ⟨x,y,eq,m,h⟩ := rd
  have z : R.connectedComponentMk x = right e := other_end ne r.2.2.1 eq m
  have up : Enter L f (left e) g := Enter.of_parent ord eq m h
  have b := c.inside (ConnectedComponent.exact z.symm) r.1
  have w : s(f (ends e.val).1,f (ends e.val).2) = across f e :=
    congrArg (Sym2.map f) (ends_eq e.val)
  refine ⟨f x,f y,congrArg (Sym2.map f) eq,h,?_,a.root c (by rwa [z])
    (by rw [z]; exact ne.symm) up,⟨_,w ▸ Sym2.mem_mk_right ..,b.symm⟩,?_⟩
  · intro t
    obtain ⟨j,q,k⟩ := c.lift t
    have eq' := c.inj q
    subst j
    exact ne (m.symm.trans ((ConnectedComponent.sound k).symm.trans z))
  intro w m u h link
  obtain ⟨j,rfl,dj⟩ := c.lift link
  have v := (zone_iff c.inj).mp (sup w m (f j) h)
  rw [← ConnectedComponent.sound dj,z] at v
  exact no v

end Replay

end
end CoulombR3.Section3.Coordinates
