import CoulombR3.Section3.CoordinatesPrune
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

def across (f : W → V) (e : Live D R) := Sym2.map f e.val

def TwinLeaf (L : Layout V) (f : W → V) (e : Live D R) :=
  ∀ x y, s(x,y) = e.val → L.anchor (f x) = L.anchor (f y)

def Read (L : Layout V) (f : W → V) (v : R.ConnectedComponent) (e : Live D R) :=
  ∃ x y, s(x,y) = e.val ∧ R.connectedComponentMk y = v ∧ L.parent (f y) = some (f x)

def ReadLog (L : Layout V) (f : W → V) (P : Record D R) :=
  ∀ v e, (v,e) ∈ P → Read L f v e

omit [Fintype W] in
lemma ReadLog.log {P : Record D R} (r : ReadLog L f P) (ord : L.Earlier d) : Log L f P := by
  intro v e m
  obtain ⟨x,y,eq,b,h⟩ := r v e m
  exact Enter.of_parent ord eq b h

lemma other_end (ne : v ≠ w) (t : touches left right g w)
    (a : s(x,y) = g.val) (b : R.connectedComponentMk y = v) :
    R.connectedComponentMk x = w := by
  have d := Sym2.eq_iff.mp ((ends_eq g.val).trans a.symm)
  unfold touches left right at t
  rcases d with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at t <;> grind

lemma parallel (c : Chart M f R o) (h : L.Rooted M d)
    (ne : R.connectedComponentMk x ≠ R.connectedComponentMk y)
    (l : Leaf left right o S (R.connectedComponentMk x) g)
    (r : Leaf left right o S (R.connectedComponentMk y) g)
    (a : Read L f (R.connectedComponentMk x) g) (eq : TwinLeaf L f g) :
    Stops L M (f x) (f y) ∧ Stops L M (f y) (f x) := by
  obtain ⟨i,j,b,p,q⟩ := a
  have e := other_end ne r.2.2.1 b p
  have u := c.inside (ConnectedComponent.exact p.symm) l.1
  have w := c.inside (ConnectedComponent.exact e.symm) r.1
  have z := eq i j b
  have g' := h.anchor u
  have y' := h.anchor w
  have t : L.anchor (f x) = L.anchor (f y) := g'.trans (z.symm.trans y'.symm)
  exact ⟨.inr ⟨_,_,u,w,.inl ⟨q,g'.symm⟩,t⟩,
    .inr ⟨_,_,w,u,.inr ⟨q,g'.symm.trans t⟩,t.symm⟩⟩

lemma guarded (c : Chart M f R o) (a : Flow L f o J) {Z : Finset (Sym2 V)}
    (z : ∀ e ∈ Z, ∀ j ∈ e, j ∈ zone f o J)
    (l : ¬Awake o J (left e)) (r : ¬Awake o J (right e))
    (st : Stops L M (f (ends e.val).1) (f (ends e.val).2) ∧
      Stops L M (f (ends e.val).2) (f (ends e.val).1)) :
    Guard L M Z (across f e) := by
  have eq : across f e = s(f (ends e.val).1,f (ends e.val).2) :=
    congrArg (Sym2.map f) (ends_eq e.val).symm
  rw [eq]
  refine ⟨⟨_,a.closed c,?_,z⟩,?_⟩
  · intro i hi
    rcases Sym2.mem_iff.mp hi with rfl|rfl
    · exact fun t => l ((zone_iff c.inj).mp t)
    exact fun t => r ((zone_iff c.inj).mp t)
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact st.1
  exact st.2

end Replay

end
end CoulombR3.Section3.Coordinates
