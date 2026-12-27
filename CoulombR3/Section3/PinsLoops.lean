import CoulombR3.Section3.PinsGap
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}



variable {V : Type} [Fintype V]

def shortLoops (D : SimpleGraph V) (k : ℕ) :=
  Finset.univ.filter fun e => ∃ S : Finset (Sym2 V), loopSet D S ∧ S.card ≤ k ∧ e ∈ S

/-- All possible short loops may be allowed at once. A new loop containing
a fresh edge raises the nullity by at least one. -/
theorem shortLoops_card (D : SimpleGraph V) (k : ℕ) :
    (shortLoops D k).card ≤ graphNullity D * k := by
  let pool := Finset.univ.filter (fun J : SimpleGraph V =>
    J ≤ D ∧ J.edgeSet.ncard ≤ graphNullity J * k)
  have ne : pool.Nonempty :=
    ⟨⊥,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bot_le,by simp⟩⟩
  obtain ⟨J,hj,best⟩ := pool.exists_max_image graphNullity ne
  obtain ⟨jd,size⟩ := (Finset.mem_filter.mp hj).2
  suffices sub : (shortLoops D k : Set (Sym2 V)) ⊆ J.edgeSet by
    have h := Set.ncard_le_ncard sub
    rw [Set.ncard_coe_finset] at h
    exact h.trans (size.trans (Nat.mul_le_mul_right _ (rank_mono jd)))
  intro e he
  obtain ⟨S,⟨x,p,hp,rfl⟩,card,mem⟩ := (Finset.mem_filter.mp he).2
  by_contra miss
  let F : Set (Sym2 V) := ↑p.edges.toFinset
  let A := (J.edgeSet ∪ F)ᶜ
  let K := D.deleteEdges A
  have kd : K ≤ D := deleteEdges_le _
  have le : J ≤ K.deleteEdges {e} := by
    intro a b h
    change s(a,b) ∈ (K.deleteEdges {e}).edgeSet
    rw [edgeSet_deleteEdges,show K.edgeSet = D.edgeSet \ A from edgeSet_deleteEdges _]
    exact ⟨⟨jd h,fun u => u (.inl h)⟩,fun v => miss ((show s(a,b) = e from v) ▸
      (show s(a,b) ∈ J.edgeSet from h))⟩
  have out (f) (h : f ∈ p.edges) : f ∉ A :=
    fun u => u (.inr (List.mem_toFinset.mpr h))
  have cyc : e ∈ cyclic K := cyclic_iff.mpr ⟨_,⟨_,_,hp.toDeleteEdges D A out,rfl⟩,by
    unfold Walk.toDeleteEdges; erw [Walk.edges_transfer]; exact mem⟩
  have step := drop_rank cyc
  have grow : graphNullity J < graphNullity K := by
    have := rank_mono le
    omega
  have sub : K.edgeSet ⊆ J.edgeSet ∪ F := by
    unfold K; rw [edgeSet_deleteEdges]
    exact fun _ h => not_not.mp h.2
  have small : K.edgeSet.ncard ≤ graphNullity K*k := by
    have h := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
    unfold F at h
    rw [Set.ncard_coe_finset] at h
    have l := Nat.mul_le_mul_right k grow
    change (graphNullity J+1)*k ≤ _ at l
    rw [Nat.succ_mul] at l
    omega
  exact (not_le.mpr grow) (best K (Finset.mem_filter.mpr ⟨Finset.mem_univ _,kd,small⟩))


end
end CoulombR3.Section3.Pins
