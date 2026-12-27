import CoulombR3.Section3.CoordinatesParallel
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

inductive Move (V : Type)
  | weak : Sym2 V → Move V
  | ordinary : Sym2 V → Option (Sym2 V) → Move V
  | group : Finset (Sym2 V) → Move V

def Move.edges {I : Type} : Move I → Finset (Sym2 I)
  | .weak e | .ordinary e _ => {e}
  | .group B => B

def covered {I : Type} [DecidableEq I] (l : List (Move I)) := l.foldr (fun s a => s.edges ∪ a) ∅

@[simp] lemma covered_nil {I : Type} [DecidableEq I] : covered (I:=I) [] = ∅ := rfl
@[simp] lemma covered_cons {I : Type} [DecidableEq I] (a : Move I) (b : List (Move I)) :
    covered (a::b) = a.edges ∪ covered b := rfl
@[simp] lemma covered_append {I : Type} [DecidableEq I] (a b : List (Move I)) :
    covered (a++b) = covered a ∪ covered b := by
  induction a <;> simp_all [Finset.union_assoc]

def Agree (L : Layout V) (r : Option (Sym2 V)) :=
  ∀ i j, r = some s(i,j) → L.anchor i = L.anchor j

def Anchored (L : Layout V) (l : List (Move V)) :=
  ∀ e r, Move.ordinary e r ∈ l → Agree L r

structure Rates (V : Type) where
  mass : Sym2 V → ℝ
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  chord : ℕ → Sym2 V → Prop

def Check (L : Layout V) (M : SimpleGraph V) (q : Rates V) (i : ℕ)
    (Z : Finset (Sym2 V)) : Move V → Prop
  | .weak e => q.mass e ≤ q.lo i
  | .ordinary e r => q.mass e ≤ q.hi i ∧ (Agree L r → Guard L M Z e)
  | .group T => ∀ e ∈ T, q.chord i e

inductive Book (L : Layout V) (M : SimpleGraph V) (q : Rates V)
    (Z : Finset (Sym2 V)) : ℕ → List (Move V) → ℕ → Prop
  | nil (i) : Book L M q Z i [] i
  | cons {i j a l} : Check L M q i (covered l ∪ Z) a → Disjoint a.edges (covered l ∪ Z) →
      Book L M q Z (i+1) l j → Book L M q Z i (a::l) j

variable {q : Rates V} {Z : Finset (Sym2 V)} {i j k : ℕ} {l m : List (Move V)}

lemma Book.append (a : Book L M q (covered m ∪ Z) i l j) (b : Book L M q Z j m k) :
    Book L M q Z i (l++m) k := by
  induction a with
  | nil => exact b
  | cons h d _ ih =>
    rw [List.cons_append]
    exact .cons (by rwa [covered_append,Finset.union_assoc])
      (by rwa [covered_append,Finset.union_assoc]) (ih b)

lemma Book.length (b : Book L M q Z i l j) : j = i + l.length := by
  induction b with
  | nil => rfl
  | cons _ _ _ ih => simp; omega

lemma Anchored.tail {a : Move V} (h : Anchored L (a::l)) : Anchored L l :=
  fun _ _ m => h _ _ (List.mem_cons_of_mem _ m)

def Supported (f : W → V) (o : Option R.ConnectedComponent)
    (S : Finset (Live D R)) (Z : Finset (Sym2 V)) :=
  ∀ e ∈ Z, ∀ j ∈ e, j ∈ zone f o S

lemma Supported.mono (s : Supported f o J Z) (sub : J ⊆ S) : Supported f o S Z := by
  intro e h v t
  obtain ⟨x,eq,r⟩ := s e h v t
  exact ⟨x,eq,r.mono sub⟩

lemma Supported.union {Y : Finset (Sym2 V)} (s : Supported f o J Z) (r : Supported f o J Y) :
    Supported f o J (Z ∪ Y) := fun e h =>
  (Finset.mem_union.mp h).elim (s e) (r e)

lemma Supported.one (o : Option R.ConnectedComponent) (h : e ∈ S) :
    Supported f o S {across f e} := by
  intro a b i t
  rw [Finset.mem_singleton.mp b,across] at t
  obtain ⟨x,b,rfl⟩ := Sym2.mem_map.mp t
  obtain ⟨y,eq⟩ := Sym2.mem_iff_exists.mp b
  exact ⟨x,rfl,.inr ⟨e,h,contact eq.symm⟩⟩

end Replay

end
end CoulombR3.Section3.Coordinates
