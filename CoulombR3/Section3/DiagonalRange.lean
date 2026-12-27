import CoulombR3.Section3.DiagonalExtension
import CoulombR3.Section3.DiagonalStopped
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior
abbrev Family (V : Type) := Finset (Sym2 V)

def vertices (H : Support V) := (Set.toFinite H.verts).toFinset

def touchVerts (H : Support V) (D : Family V) := vertices H ∪ D.biUnion Sym2.toFinset

def edgeRank (r : Rules V) (D : Family V) :=
  (edges r.H ∪ D).card + 1 + ((edges r.H ∪ D) ∩ r.F).card - (touchVerts r.H D).card

def atLimit (r : Rules V) : Family V → Prop :=
  stopAt (edges r.H) r.F (vertices r.H) r.K r.n r.δ

def outer (r : Rules V) (D : Family V) := D \ edges r.H

def grade (r : Rules V) (D : Family V) := edgeRank r D - exteriorRank r.F r.H

def permitted (r : Rules V) (J : Family V) (R : ℕ) :=
  J.powerset.filter fun D => (outer r D).card ≤ r.n ∧ edgeRank r D ≤ R

lemma rank_empty (r : Rules V) : edgeRank r ∅ = exteriorRank r.F r.H := by
  unfold edgeRank touchVerts exteriorRank
  rw [show Finset.biUnion (∅ : Family V) Sym2.toFinset = ∅ by simp,Finset.union_empty,Finset.union_empty]
  have m : ((edges r.H ∩ r.F : Finset _) : Set _) = r.H.edgeSet ∩ (r.F : Set _) := by
    ext; simp [edges]
  rw [← m,Set.ncard_coe_finset]
  unfold vertices edges
  rw [← Set.ncard_eq_toFinset_card,← Set.ncard_eq_toFinset_card]

lemma rank_incr (r : Rules V) (D : Family V) (e : Sym2 V) :
    edgeRank r (insert e D) ≤ edgeRank r D + 2 := by
  have a : edges r.H ∪ insert e D = insert e (edges r.H ∪ D) := by ext; simp
  have b : (edges r.H ∪ insert e D) ∩ r.F ⊆ insert e ((edges r.H ∪ D) ∩ r.F) := by
    rw [a]
    intro x; simp; tauto
  have h : touchVerts r.H D ⊆ touchVerts r.H (insert e D) := by
    apply Finset.union_subset_union (Finset.Subset.refl _)
    apply Finset.biUnion_subset_biUnion_of_subset_left
    exact Finset.subset_insert _ _
  have d := (Finset.card_le_card b).trans (Finset.card_insert_le _ _)
  have c : (edges r.H ∪ insert e D).card ≤ (edges r.H ∪ D).card + 1 := by
    rw [a]; exact Finset.card_insert_le _ _
  have z := Finset.card_le_card h
  unfold edgeRank
  omega

lemma outer_incr (r : Rules V) (D : Family V) (e : Sym2 V) :
    (outer r (insert e D)).card ≤ (outer r D).card + 1 := by
  apply le_trans _ (Finset.card_insert_le e _)
  apply Finset.card_le_card
  intro x
  simp [outer]; tauto

structure RangeData (r : Rules V) (R : ℕ) : Prop where
  hk : 10 ≤ r.K
  hd : 0 < r.δ
  hu : r.δ < 1/10
  rank : R = firstRank (K:=r.K) (by have := hk; omega) r.δ (-64)
  small : exteriorRank r.F r.H < firstRank (K:=r.K) (by have := hk; omega) r.δ (-30)
  positive : 0 < r.n

variable {r : Rules V} {R : ℕ}

lemma RangeData.initial (q : RangeData r R) : ¬ atLimit r ∅ := by
  change ¬(r.n ≤ (outer r ∅).card ∨ rankThreshold r.K r.δ (edgeRank r ∅) ≤ -60)
  rw [rank_empty]
  have low := (first_spec (K:=r.K) (by have := q.hk; omega) r.δ (-30)).2 _ q.small
  exact not_or.mpr ⟨by simpa [outer] using q.positive.ne',by linarith⟩

lemma RangeData.next (q : RangeData r R) (J : Family V)
    (D : Family V) (sub : D ⊆ J) (live : ¬atLimit r D)
    (e : Sym2 V) (he : e ∈ J) : insert e D ∈ permitted r J R := by
  change ¬(r.n ≤ (outer r D).card ∨ rankThreshold r.K r.δ (edgeRank r D) ≤ -60) at live
  push Not at live
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset he sub),
    (outer_incr ..).trans live.1,(rank_incr ..).trans ?_⟩
  obtain ⟨hk,hd,hu,rr,_,_⟩ := q
  let a := edgeRank r D
  have le (i : ℕ) : rankThreshold r.K r.δ i - rankThreshold r.K r.δ (i+1) ≤ 1 :=
    (rank_step29 hk hd hu i).2.trans ((div_le_iff₀ (by exact_mod_cast (show 0 < r.K by omega) :
      (0:ℝ) < r.K)).mpr (by have : (10:ℝ) ≤ r.K := by exact_mod_cast hk
                            linarith))
  have anti : StrictAnti (rankThreshold r.K r.δ) := strictAnti_nat_of_succ_lt
    fun i => sub_pos.mp (rank_step29 hk hd hu i).1
  have hR : rankThreshold r.K r.δ R ≤ -64 := by rw [rr]; exact (first_spec _ _ _).1
  change a+2 ≤ R
  have ha : -60 < rankThreshold r.K r.δ a := live.2
  by_contra! bad
  have z := anti bad
  linarith only [ha,hR,z,le a,le (a+1)]

lemma allowed_subset {J D : Family V} (h : D ∈ permitted r J R) : D ⊆ J :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp h).1

lemma RangeData.seed (q : RangeData r R) (J : Family V) (e : Sym2 V) (he : e ∈ J) :
    {e} ∈ permitted r J R := q.next J ∅ (Finset.empty_subset _) q.initial e he

lemma RangeData.grow (q : RangeData r R) (J : Family V)
    (D : Family V) (hd : D ∈ permitted r J R) (live : ¬atLimit r D)
    (e : Sym2 V) (he : e ∈ J) : insert e D ∈ permitted r J R :=
  q.next J D (allowed_subset hd) live e he

lemma outer_disjoint (r : Rules V) (D : Family V) : Disjoint (edges r.H) (outer r D) :=
  Finset.disjoint_left.mpr fun _ h m => (Finset.mem_sdiff.mp m).2 h

lemma endpoints (H : Support V) (e : Sym2 V) (h : e ∈ edges H) :
    e.toFinset ⊆ vertices H := by
  intro x hx
  induction e using Sym2.ind with
  | _ u v =>
    have q : H.Adj u v := (Set.Finite.mem_toFinset _).mp h
    rw [Sym2.mem_toFinset,Sym2.mem_iff] at hx
    rcases hx with rfl|rfl
    · exact (Set.Finite.mem_toFinset _).mpr (H.edge_vert q)
    exact (Set.Finite.mem_toFinset _).mpr (H.edge_vert q.symm)

lemma rank_outer (r : Rules V) (D : Family V) : edgeRank r (outer r D) = edgeRank r D := by
  have eq : edges r.H ∪ outer r D = edges r.H ∪ D := by
    ext
    simp [outer]
  have ve : touchVerts r.H (outer r D) = touchVerts r.H D := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset_union (Finset.Subset.refl _)
        (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset)
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact Finset.mem_union_left _ h
    obtain ⟨e,he,m⟩ := Finset.mem_biUnion.mp h
    by_cases a : e ∈ edges r.H
    · exact Finset.mem_union_left _ (endpoints _ _ a m)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,a⟩,m⟩)
  unfold edgeRank
  rw [eq,ve]

structure Along (r : Rules V) (J : Family V) {a b : V}
    (P : (⊤ : SimpleGraph V).Walk a b) : Prop where
  simple : P.IsPath
  inside : P.toSubgraph ≤ r.H
  crossing : ∀ v w, s(v,w) ∈ outer r J →
    (v ∈ P.support ∧ w ∉ r.H.verts) ∨ (w ∈ P.support ∧ v ∉ r.H.verts)
  oneInternal : (J ∩ edges r.H).card ≤ 1

variable {J D : Family V} {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}

lemma Along.old (tr : Along r J P) (x : V) (h : x ∈ P.support) :
    x ∈ r.H.verts := tr.inside.1 (by simpa using h)

lemma Along.proper (tr : Along r J P) (e : Sym2 V) (h : e ∈ J) :
    e ∈ (⊤ : SimpleGraph V).edgeSet := by
  by_cases z : e ∈ edges r.H
  · exact Subgraph.edgeSet_subset _ ((Set.Finite.mem_toFinset _).mp z)
  induction e using Sym2.ind with
  | _ v w =>
    change v ≠ w
    intro eq
    subst w
    rcases tr.crossing v v (Finset.mem_sdiff.mpr ⟨h,z⟩) with p|p <;> exact p.2 (tr.old v p.1)

lemma Along.vertices_le (tr : Along r J P) (sub : D ⊆ outer r J) :
    (touchVerts r.H D).card ≤ (vertices r.H).card + D.card := by
  induction D using Finset.induction_on with
  | empty => simp [touchVerts]
  | @insert e D he ih =>
    obtain ⟨m,ss⟩ := Finset.insert_subset_iff.mp sub
    have h := ih ss
    rw [Finset.card_insert_of_notMem he]
    induction e using Sym2.ind with
    | _ v w =>
      have cover (x : V) (hx : (s(v,w)).toFinset ⊆ insert x (vertices r.H)) :
          (touchVerts r.H (insert s(v,w) D)).card ≤ (touchVerts r.H D).card+1 := by
        apply le_trans _ (Finset.card_insert_le x _)
        apply Finset.card_le_card
        intro y hy
        rcases Finset.mem_union.mp hy with t|t
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ t)
        obtain ⟨f,hf,i⟩ := Finset.mem_biUnion.mp t
        rcases Finset.mem_insert.mp hf with rfl|u
        · rcases Finset.mem_insert.mp (hx i) with rfl|l
          · exact Finset.mem_insert_self ..
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ l)
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,u,i⟩))
      rcases tr.crossing v w m with i|i
      · have t := cover w (by simp [Sym2.toFinset_mk_eq,Finset.insert_subset_iff,vertices,tr.old v i.1])
        omega
      have t := cover v (by simp [Sym2.toFinset_mk_eq,Finset.insert_subset_iff,vertices,tr.old w i.1])
      omega

lemma Along.rank_base (tr : Along r J P) (sub : D ⊆ J) : exteriorRank r.F r.H ≤ edgeRank r D := by
  rw [← rank_empty,← rank_outer r D]
  have v := tr.vertices_le (D:=outer r D) (Finset.sdiff_subset_sdiff sub (Finset.Subset.refl _))
  have m := Finset.card_le_card (show edges r.H ∩ r.F ⊆ (edges r.H ∪ outer r D) ∩ r.F from
    Finset.inter_subset_inter (Finset.subset_union_left) (Finset.Subset.refl _))
  have eq : touchVerts r.H ∅ = vertices r.H := by simp [touchVerts]
  unfold edgeRank
  rw [eq,Finset.union_empty,Finset.card_union_of_disjoint (outer_disjoint r D)]
  omega

lemma Along.limit_iff (tr : Along r J P) (sub : D ⊆ J) :
    atLimit r D ↔ limitHit r true (outer r D).card (grade r D) := by
  have eq := Nat.add_sub_of_le (tr.rank_base sub)
  change (r.n ≤ (outer r D).card ∨ rankThreshold r.K r.δ (edgeRank r D) ≤ -60) ↔ _
  simp [limitHit,rankStop,base,grade,eq]

end
end CoulombR3.Section3.Diagonal
