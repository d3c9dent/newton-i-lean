import CoulombR3.Section3.CoordinatesGuide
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

structure Approve (L : Layout V) (M : SimpleGraph V) (q : Rates V) (i : ℕ)
    (Z : Finset (Sym2 V)) (u : Move V) : Prop where
  apply : ∀ {d} (L' : Layout V), L'.parent = L.parent → L'.Rooted M d → Check L' M q i Z u
  common : ∀ a b, u = .ordinary a (some b) → Guide L M Z a b

inductive Manual (L : Layout V) (M : SimpleGraph V) (q : Rates V)
    (Z : Finset (Sym2 V)) : ℕ → List (Move V) → ℕ → Prop
  | nil (i) : Manual L M q Z i [] i
  | cons {i j a l} : Approve L M q i (covered l ∪ Z) a → Disjoint a.edges (covered l ∪ Z) →
      Manual L M q Z (i+1) l j → Manual L M q Z i (a::l) j

variable {q : Rates V} {Z : Finset (Sym2 V)} {i j k : ℕ} {l m : List (Move V)}

lemma Manual.append (a : Manual L M q (covered m ∪ Z) i l j) (b : Manual L M q Z j m k) :
    Manual L M q Z i (l++m) k := by
  induction a with
  | nil => exact b
  | cons h d _ ih =>
    rw [List.cons_append]
    exact .cons (by rwa [covered_append,Finset.union_assoc])
      (by rwa [covered_append,Finset.union_assoc]) (ih b)

lemma Manual.length (b : Manual L M q Z i l j) : j = i + l.length := by
  induction b with
  | nil => rfl
  | cons _ _ _ ih => simp; omega


lemma Manual.book (h : Manual L M q Z i l j) {L' : Layout V}
    (p : L'.parent = L.parent) (a : L'.Rooted M d) : Book L' M q Z i l j := by
  induction h with
  | nil => exact .nil _
  | cons u v _ ih => exact .cons (u.apply _ p a) v ih

lemma approve_group {Y : Finset (Sym2 V)} (h : ∀ a ∈ Y, q.chord i a) :
    Approve L M q i Z (.group Y) := ⟨fun _ _ _ => h,by simp⟩

variable {P : Record D R}

lemma Flow.retime (h : Flow L f o S) {L' : Layout V} (b : L'.parent = L.parent) :
    Flow L' f o S := fun x p w a => h x p w (by rwa [← b])

omit [Fintype W] in
lemma ReadLog.retime (h : ReadLog L f P) {L' : Layout V} (b : L'.parent = L.parent) :
    ReadLog L' f P := by
  intro v e m
  obtain ⟨i,j,q,r,a⟩ := h v e m
  exact ⟨i,j,q,r,by rwa [b]⟩

end Replay

end
end CoulombR3.Section3.Coordinates
