import CoulombR3.Section3.CoordinatesCrossing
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


variable {V : Set (Fin n)}

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

open Reduction.Blocks
variable {M : SimpleGraph V} {i j : V} {t u : ℝ}

namespace Layout

variable {d : V → ℕ} {p q : V}

def Below (L : Layout V) (p i : V) :=
  Relation.ReflTransGen (fun x y => L.parent y = some x) p i

lemma Below.refl (L : Layout V) (i : V) : L.Below i i := Relation.ReflTransGen.refl

lemma Below.grow (h : L.Below i p) (e : L.parent j = some p) : L.Below i j :=
  Relation.ReflTransGen.tail h e

lemma Below.depth (h : L.Below i j) (ord : L.Earlier d) : d i ≤ d j := by
  unfold Below at h
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (ord _ _ e).le

structure Rooted (L : Layout V) (M : SimpleGraph V) (d : V → ℕ) : Prop where
  ord : L.Earlier d
  mt : Matching M
  joins : ∀ ⦃i j⦄, M.Adj i j → L.parent i = some j ∨ L.parent j = some i
  same : ∀ ⦃i j⦄, M.Adj i j → L.anchor i = L.anchor j

def Head (L : Layout V) (M : SimpleGraph V) (q : V) :=
  ∀ p, L.parent q = some p → ¬ M.Reachable q p

lemma Rooted.height (o : L.Rooted M d) (h : L.Head M q) (e : M.Reachable q i) :
    d q ≤ d i := by
  rcases pair_reach o.mt e with rfl|e
  · exact le_rfl
  rcases o.joins e with a|a
  · exact (h _ a e.reachable).elim
  exact (o.ord _ _ a).le

lemma Rooted.entry (o : L.Rooted M d) (j : V) :
    ∃ q, L.Head M q ∧ M.Reachable q j ∧ (q = j ∨ L.parent j = some q) := by
  by_cases h : L.Head M j
  · exact ⟨j,h,.rfl,.inl rfl⟩
  unfold Head at h
  push Not at h
  obtain ⟨i,a,m⟩ := h
  refine ⟨i,?_,m.symm,.inr a⟩
  intro p b r
  have x := o.ord _ _ a
  have y := o.ord _ _ b
  rcases pair_reach o.mt m with e|m
  · subst j; omega
  rcases pair_reach o.mt r with e|r
  · subst p; omega
  have e := o.mt _ _ _ m.symm r
  subst p; omega

lemma Rooted.anchor (o : L.Rooted M d) (h : M.Reachable i j) :
    L.anchor i = L.anchor j := by
  rcases pair_reach o.mt h with rfl|a
  · rfl
  exact o.same a

variable (o : L.Rooted M d) (fit : L.Fits a) (reg : (L.matrix ha A).det ≠ 0)
include o fit reg

lemma Rooted.together (h : M.Reachable i j) (u : ℝ) (p : V) (x : R3) :
    L.column ha A u p x (L.anchor i) i = L.column ha A u p x (L.anchor i) j := by
  rcases pair_reach o.mt h with rfl|h
  · rfl
  exact Link.anchor_eq (L:=L) (p:=i) (q:=j) (s:=L.anchor i)
    ((o.joins h).imp (fun a => ⟨a,rfl⟩) (fun a => ⟨a,(o.same h).symm⟩)) fit reg u p x

lemma Rooted.copy (h : M.Reachable j q) (e : L.parent q = some p) (u : ℝ) (i : V) (x : R3) :
    L.column ha A u i x (L.anchor j) j = L.column ha A u i x (L.anchor j) p := by
  rw [o.together fit reg h u i x,o.anchor h]
  exact Link.anchor_eq (L:=L) (p:=q) (q:=p) (.inl ⟨e,rfl⟩) fit reg u i x

lemma Rooted.predecessor (u : ℝ) (i : V) (x : R3)
    (ne : ¬ Shut M j (L.column ha A u i x (L.anchor j))) :
    ∃ q p, L.Head M q ∧ M.Reachable q j ∧ (q = j ∨ L.parent j = some q) ∧
      L.parent q = some p ∧ L.column ha A u i x (L.anchor j) p ≠ 0 := by
  obtain ⟨b,hb,r,h⟩ := o.entry j
  have bad : L.column ha A u i x (L.anchor j) j ≠ 0 := by
    intro z; exact ne fun k hk => (o.together fit reg hk _ _ _).symm.trans z
  cases v : L.parent b with
  | none =>
    rw [o.together fit reg r.symm u i x,o.anchor r.symm] at bad
    exact (bad ((L.root v _).symm.trans (L.measurements ha A fit reg u _ b))).elim
  | some a =>
    rw [o.copy fit reg r.symm v] at bad
    exact ⟨b,a,hb,r,h,v,bad⟩

end Layout

end
end CoulombR3.Section3.Coordinates
