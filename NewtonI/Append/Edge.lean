import NewtonI.Append.Stamps

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Append
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {u v x y : V} {e f : Sym2 V} {n m j R : ℕ}
variable {w : Sym2 V → ℝ} {wl : Sym2 V → Fin m → ℝ} {M C : ℝ}
variable {D H J : Support V} {F : Finset (Sym2 V)}
local notation "rk" => CoulombR3.Section3.exteriorRank

lemma monotone (hw : ∀ e l, 0 ≤ wl e l) {B : ℝ} (hb : C ≤ B) :
    supportSumF M C w wl D ≤ supportSumF M B w wl D := by
  rw [capped,capped]
  apply mul_le_mul_of_nonneg_left _ (capFactor_pos _ _ _).le
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun X hx => member.mpr ⟨(member.mp hx).1,(member.mp hx).2.trans (by exact_mod_cast hb)⟩)
    (fun _ _ _ => edgeWeightProd_nonneg _ hw _)

lemma graft_weight (hm : 0 < M) (hw : ∀ e l, 0 ≤ wl e l) (hw' : ∀ e, ∑ l, wl e l = w e)
    (hu : u ∈ D.verts) (h : (⊤ : SimpleGraph V).Adj u v) (he : s(u,v) ∉ D.edgeSet)
    (hl : ∀ x y, (x = u ∨ x = v) → D.Adj x y → w s(x,y) ≤ M) :
    w s(u,v) * supportSumF M C w wl D ≤
      supportSumF M (C+138) w wl (D ⊔ (⊤ : SimpleGraph V).subgraphOfAdj h) := by
  have hp : ∀ e, 0 ≤ w e := by
    intro e
    rw [← hw']
    exact Finset.sum_nonneg (fun _ _ => hw _ _)
  have hd : Disjoint ((⊤ : SimpleGraph V).subgraphOfAdj h).edgeSet D.edgeSet := by
    rwa [edgeSet_subgraphOfAdj,Set.disjoint_singleton_left]
  have hcap := exterior_cap w hp hm _ _ hd (fun x y hx => hl x y hx)
  rw [capFactor_eq_one_of_isAcyclic hm w _ (IsTree.coe_subgraphOfAdj h).isAcyclic
    (fun e _ => hp e),one_mul,sup_comm] at hcap
  rw [capped,capped,hcap,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (extend_mass hw hw' hu h he) (capFactor_pos _ _ _).le

lemma graft_rank (hc : D.Connected) (hu : u ∈ D.verts) (h : (⊤ : SimpleGraph V).Adj u v)
    (he : s(u,v) ∉ D.edgeSet) (hf : s(u,v) ∉ F) :
    rk F (D ⊔ (⊤ : SimpleGraph V).subgraphOfAdj h) =
      rk F D + if v ∈ D.verts then 1 else 0 := by
  have hi := hc.coe.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,coe_edgeSet_ncard] at hi
  have hs : insert s(u,v) D.edgeSet ∩ (F : Set _) = D.edgeSet ∩ (F : Set _) := by
    ext z
    simp only [mem_inter_iff,mem_insert_iff,Finset.mem_coe]
    grind
  unfold CoulombR3.Section3.exteriorRank
  rw [touch_edges29 D h,touch_verts29 D hu h,hs,Set.ncard_insert_of_notMem he]
  split
  next hv => rw [insert_eq_of_mem hv]; omega
  next hv => rw [Set.ncard_insert_of_notMem hv]; omega

/- Only the graph edges, excluding all prescribed pairs, are needed to recover
the original connected support. -/
omit [Fintype V] in
lemma support_eq (hc : D.Connected) (he : D.edgeSet.Nonempty) :
    D.verts = D.support := by
  refine Set.Subset.antisymm ?_ D.support_subset_verts
  have : Nontrivial D.verts := by
    obtain ⟨e,h⟩ := he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : D.Adj a b := h
      exact ⟨⟨a,D.edge_vert hab⟩,⟨b,D.edge_vert hab.symm⟩,
        fun q => (D.adj_sub hab).ne (congrArg Subtype.val q)⟩
  intro v hv
  have p : (⟨v,hv⟩ : D.verts) ∈ D.coe.support := by
    rw [hc.coe.preconnected.support_eq_univ]; exact Set.mem_univ _
  rw [SimpleGraph.mem_support] at p
  obtain ⟨x,hx⟩ := p
  exact ⟨x.1,hx⟩

omit [Fintype V] in
lemma recover (hc : D.Connected) (he : D.edgeSet.Nonempty)
    (hc' : J.Connected) (he' : J.edgeSet.Nonempty) (h : D.edgeSet = J.edgeSet) : D = J := by
  have ha : D.Adj = J.Adj := by
    funext x y
    exact propext (Set.ext_iff.mp h s(x,y))
  apply Subgraph.ext _ ha
  rw [support_eq hc he,support_eq hc' he']
  ext x
  change (∃ y, D.Adj x y) ↔ (∃ y, J.Adj x y)
  rw [ha]

end
end NewtonI.Append
