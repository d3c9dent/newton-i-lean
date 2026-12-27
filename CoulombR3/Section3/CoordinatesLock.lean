import CoulombR3.Section3.CoordinatesMarks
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
    {a₁ b₁ : Sym2 V} {u v₁ : V} {L' : Layout V} {d' : V → ℕ}

lemma Manual.trim (h : Manual L M q Z i l j) {Z' : Finset (Sym2 V)} (b : Z' ⊆ Z) :
    Manual L M q Z' i l j := by
  induction h with
  | nil => exact .nil _
  | @cons i j a l s dis m ih =>
    have le : covered l ∪ Z' ⊆ covered l ∪ Z := Finset.union_subset_union (Finset.Subset.refl _) b
    refine .cons ⟨?_,?_⟩ (dis.mono_right le) ih
    · intro d L' e o
      have g := s.apply L' e o
      cases a with
      | weak => exact g
      | group => exact g
      | ordinary x r =>
        refine ⟨g.1,?_⟩
        intro u
        obtain ⟨⟨a,t,w,r⟩,p⟩ := g.2 u
        exact ⟨⟨a,t,w,fun f m => r f (le m)⟩,p⟩
    intro e g r
    obtain ⟨x,y,t,p,n,z,f,v⟩ := s.common e g r
    exact ⟨x,y,t,p,n,z,f,fun a w => v a (le w)⟩

lemma Manual.get (h : Manual L M q Z i l j) (ord : L.Earlier d) (x : Need L M l u a₁) :
    lock L M l u = some a₁ := by
  unfold lock
  split
  · rename_i z; exact congrArg some (h.unique ord z.choose_spec x)
  · rename_i z; exact (z ⟨_,x⟩).elim

lemma Manual.edge (_h : Manual L M q Z i l j) (p : lock L M l u = some a₁) :
    ∃ x y, s(x,y) = a₁ ∧ L.parent y = some x := by
  unfold lock at p
  split at p
  · rename_i z
    obtain ⟨x,y,t,r,_⟩ := z.choose_spec.2
    exact ⟨x,y,t.trans (Option.some.inj p),r⟩
  contradiction

def setRoot (L : Layout V) (M : SimpleGraph V) (l : List (Move V))
    (t : Pins.Times n) (r : V → ℝ) (u : V) :=
  (lock L M l u).elim (r u) (fun e => PinMoment.pin (t (Sym2.map Subtype.val e)))

variable {F₀ : SimpleGraph V} {z : V → V} {t : Pins.Times n} {r : V → ℝ}

lemma Manual.agree (h : Manual L M q Z i l j) (same : L'.parent = L.parent)
    (b : Tree.Basis L' F₀ M z t (setRoot L M l t r)) :
    Anchored L' l := by
  rintro e (_|g) m v w k
  · contradiction
  obtain rfl := Option.some.inj k
  obtain ⟨x,y,p,par,away,prior,_,_⟩ := h.guide m
  have pa : L'.parent y = some x := by rwa [same]
  obtain ⟨a,head,rch,_⟩ := b.rooted.entry x
  have none : L'.parent a = none := by
    cases eq : L'.parent a with
    | none => rfl
    | some u => exact (head u eq (rch.trans (prior a u rch.symm (by rwa [← same])))).elim
  have ord : L.Earlier (Tree.ht F₀ z) := by unfold Layout.Earlier; rw [← same]; exact b.ord
  have z := h.get ord (show Need L M l a s(v,w) from ⟨⟨_,m⟩,x,y,p,par,rch.symm⟩)
  have eq : L'.anchor x = L'.anchor y := by
    rw [← b.rooted.anchor rch,Layout.anchor,Layout.anchor,b.root_time none,
      b.other pa (fun h => away h.symm.reachable),setRoot,z,← p]
    simp [PinMoment.pin]
  rcases Sym2.eq_iff.mp p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact eq
  exact eq.symm

end Replay

end
end CoulombR3.Section3.Coordinates
