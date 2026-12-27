import CoulombR3.Section3.CoordinatesSeal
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

def Mark (L : Layout V) (M : SimpleGraph V) (u : V) (g : Sym2 V) :=
  ∃ x y, s(x,y) = g ∧ L.parent y = some x ∧ M.Reachable x u

def Need (L : Layout V) (M : SimpleGraph V) (l : List (Move V)) (u : V) (g : Sym2 V) :=
  (∃ e, Move.ordinary e (some g) ∈ l) ∧ Mark L M u g

def lock (L : Layout V) (M : SimpleGraph V) (l : List (Move V)) (u : V) :=
  if h : ∃ g, Need L M l u g then some h.choose else none

lemma origin (ord : L.Earlier d) (a : Mark L M u b₁)
    {x y} (t : s(x,y) = b₁) (p : L.parent y = some x) : M.Reachable x u := by
  obtain ⟨j,k,f,g,w⟩ := a
  rcases Sym2.eq_iff.mp (f.trans t.symm) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact w
  exact ((ord _ _ g).not_ge (ord _ _ p).le).elim

lemma hit_covered {t : Move V} (m : t ∈ l) : t.edges ⊆ covered l := by
  induction l with
  | nil => simp at m
  | cons a l ih =>
    rcases List.mem_cons.mp m with rfl|b
    · exact Finset.subset_union_left
    exact (ih b).trans Finset.subset_union_right

lemma Manual.guide (h : Manual L M q Z i l j) (m : Move.ordinary a₁ (some b₁) ∈ l) :
    Guide L M Z a₁ b₁ := by
  induction h with
  | nil => contradiction
  | cons s _ _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨x,y,t,p,n,b,e,r⟩ := s.common _ _ rfl
      exact ⟨x,y,t,p,n,b,e,fun w m => r w (Finset.mem_union_right _ m)⟩
    exact ih m

lemma Guide.excludes (a : Guide L M Z a₁ b₁) (h : Mark L M u b₁) (ord : L.Earlier d) :
    (∃ p ∈ a₁, M.Reachable u p) ∧ ∀ w ∈ Z, ∀ p ∈ w, ¬ M.Reachable u p := by
  obtain ⟨x,y,t,p,_,_,⟨v,m,r⟩,k⟩ := a
  have z := origin ord h t p
  exact ⟨⟨v,m,z.symm.trans r⟩,fun w m v g f => k w m v g (z.trans f)⟩

lemma Manual.unique (h : Manual L M q Z i l j) (ord : L.Earlier d)
    (x : Need L M l u a₁) (y : Need L M l u b₁) : a₁ = b₁ := by
  induction h with
  | nil => obtain ⟨⟨_,a⟩,_⟩ := x; contradiction
  | @cons i j a l s dis m ih =>
    have no {e f g k} (a' : a = .ordinary e (some g))
        (b : Move.ordinary f (some k) ∈ l) (x₁ : Mark L M u g) (x₂ : Mark L M u k) : False := by
      obtain ⟨p,t,r⟩ := ((m.guide b).excludes x₂ ord).1
      exact ((s.common _ _ a').excludes x₁ ord).2 f (Finset.mem_union_left _
        (hit_covered b (Finset.mem_singleton_self f))) p t r
    obtain ⟨⟨e,a'⟩,x⟩ := x
    obtain ⟨⟨f,b⟩,y⟩ := y
    rcases List.mem_cons.mp a' with g|g <;> rcases List.mem_cons.mp b with k|k
    · exact Option.some.inj (Move.ordinary.inj (g.trans k.symm)).2
    · exact (no g.symm k x y).elim
    · exact (no k.symm g y x).elim
    exact ih ⟨⟨e,g⟩,x⟩ ⟨⟨f,k⟩,y⟩

end Replay

end
end CoulombR3.Section3.Coordinates
