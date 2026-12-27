import CoulombR3.Section2.ReduceChord
import CoulombR3.Section2.ReduceSeed
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync

lemma spanning (w : Sym2 V → ℝ) (con : A.Connected) :
    (kruskalForest w A).verts = A.verts ∧ (kruskalForest w A).coe.IsTree ∧
    (edges A \ edges (kruskalForest w A)).card = d A := by
  have eq : (kruskalForest w A).verts = A.verts := kruskalFold_verts .. 
  have t : (kruskalForest w A).coe.IsTree := by
    obtain ⟨x,hx⟩ := con.nonempty
    have : Nonempty (kruskalForest w A).verts := ⟨⟨x,eq.ge hx⟩⟩
    refine ⟨⟨?_⟩,kruskalForest_isAcyclic ..⟩
    · intro u v
      exact (kruskal_spans w A ⟨u.val,eq.le u.property⟩ ⟨v.val,eq.le v.property⟩).mpr
        (con.coe.preconnected ..)

  have sz := (isTree_iff_connected_and_card.mp t).2
  rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,Nat.card_coe_set_eq,eq] at sz
  refine ⟨eq,t,?_⟩
  rw [Finset.card_sdiff_of_subset (mono_edges (kruskalForest_le w A)),card_edges,card_edges]
  unfold d
  omega

lemma keeps_max (w : Sym2 V → ℝ) {u v : V} (uv : A.Adj u v)
    (peak : ∀ x, A.Adj v x → s(v,x) ≠ s(u,v) → w s(v,x) < w s(u,v)) :
    s(u,v) ∈ (kruskalForest w A).edgeSet := by
  by_contra miss
  obtain ⟨p,_,path⟩ := chord_path w uv
  have nz : p.edges ≠ [] := by
    intro h
    have len : p.length = 0 := by rw [← Walk.length_edges,h]; rfl
    exact (A.adj_sub uv).ne (Walk.eq_of_length_eq_zero len).symm
  have head := List.head_mem nz
  rw [Walk.head_edges_eq_mk_start_snd nz] at head
  obtain ⟨m,h⟩ := path _ head
  exact h.not_gt (peak _ (Subgraph.edgeSet_mono (kruskalForest_le w A) m)
    (fun eq => miss (eq ▸ m)))

theorem unsync {q : Sym2 V → ℝ → ℝ} {w : Sym2 V → ℝ} {a b ε : ℝ} {k : ℕ}
    (safe : ¬ Test (· < ·) G q w k a b ε)
    (con : A.Connected) (sz : A.edgeSet.ncard ≤ k)
    (lo : ∀ f ∈ A.edgeSet, a < w f)
    (hi : graphNullity A.coe < 2 → ∀ f ∈ A.edgeSet, b < w f)
    (F : Finset (Sym2 V)) (peak : ∀ u v, s(u,v) ∈ F → A.Adj u v →
      ∀ x, A.Adj v x → s(v,x) ≠ s(u,v) → w s(v,x) < w s(u,v)) :
    ∃ T : G.Subgraph, T ≤ A ∧ T.verts = A.verts ∧ T.coe.IsTree ∧
      (edges A \ edges T).card = d A ∧ (∀ f ∈ F, f ∈ A.edgeSet → f ∈ T.edgeSet) ∧
      ∀ u v, ∀ uv : A.Adj u v, s(u,v) ∉ T.edgeSet →
        ∃ p : G.Walk v u, (Walk.cons (A.adj_sub uv) p).IsCycle ∧
          (∀ f ∈ p.edges, f ∈ T.edgeSet ∧ w s(u,v) ≤ w f) ∧
          cycleSpan q (insert s(u,v) p.edges.toFinset) (Finset.insert_nonempty ..) * w s(u,v) ≤ ε := by
  obtain ⟨eq,t,sz'⟩ := spanning w con
  refine ⟨_,kruskalForest_le w A,eq,t,sz',?_,fun _ _ uv miss =>
    sync_chord safe con sz lo hi uv miss⟩
  intro f
  induction f using Sym2.inductionOn with
  | _ u v => exact fun hf h => keeps_max w h (peak u v hf h)

end
end CoulombR3.Section2.Reduction


