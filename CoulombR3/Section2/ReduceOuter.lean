import CoulombR3.Section2.ReduceTrueChord
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) outerEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}
lemma outer_light {o : Option M.ConnectedComponent} {S : Finset (Live D M)} {w : Sym2 V → ℝ} {a b : ℕ → ℝ}
    {i C Q} (r : Run left right o (fun e : Live D M => priority M w e.val) a b i S C Q K)
    {x : Live D M} (h : x ∈ C) :
    ∃ n, i ≤ n ∧ n < i+C.length ∧ (w x.val ≤ a n ∨ w x.val ≤ b n) := by
  induction r with
  | done => simp at h
  | @next S i e J K P C Q c f _ _ ih =>
    rw [List.length_cons]
    rcases List.mem_cons.mp h with rfl|h
    · refine ⟨i,le_rfl,by omega,?_⟩
      rcases f with h|h
      · exact .inl (by simpa [priority,x.property.2] using h.2)
      exact .inr (by simpa [priority,x.property.2] using h.2.2.1)
    obtain ⟨n,l,u,d⟩ := ih h
    exact ⟨n,by omega,by omega,d⟩


theorem outer_indexed {o : V} (ext : Exterior A D M o)
    {N η α b₀ δ : ℝ} {w : Sym2 V → ℝ} {g k : ℕ} {I : G.Subgraph}
    {a b γ β ε : ℕ → ℝ} {q : Sym2 V → ℝ → ℝ} {i j : ℕ}
    (hn : 1 < N) (hp : 0 < α) (hd : 0 < δ) (hs : δ < 1/10)
    (endA : Ended N η α b₀ w g k I A) (rank : graphNullity G < g)
    (peak : ∀ u v, u ∉ A.verts → M.Adj u v →
      ∀ t, D.Adj v t → s(v,t) ≠ s(u,v) → w s(v,t) < w s(u,v))
    {S : Finset (Live D M)} {L : List (Sym2 V)}
    (s : Schedule D M (some (M.connectedComponentMk o)) (priority M w) a b i S L j)
    (U : Finset (Live D M)) (keep : ∀ e ∈ S, e.val ∉ L → e ∈ U)
    (H : SimpleGraph V) (retain : ∀ e ∈ (liftGraph U).edgeSet, e ∉ A.edgeSet → e ∈ H.edgeSet)
    (data : ∀ n, i ≤ n → n < j →
      γ n < α ∧ b₀ ≤ β n ∧ 0 < β n ∧ β n < 1 ∧ size g (β n) ≤ k ∧
      a n = N^(-γ n) ∧ b n = N^(β n) ∧ a n ≤ b n ∧
      (∀ e ∈ M.edgeSet, e ∉ A.edgeSet → N^(β n) < w e) ∧
      (∀ B : G.Subgraph, B.Connected → B.coe.IsAcyclic → B.edgeSet.ncard ≤ ⌈2/β n⌉₊+1 →
        ∏ e ∈ edges B, w e ≤ N^(1+δ)) ∧
      ¬ Test (· < ·) G q w (size g (β n)) (a n) (b n) (ε n)) :
    ∀ e ∈ L, Indexed G H w q a b ε i j e := by
  induction s with
  | @stop i S C Q r =>
    skip
    intro e he
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp he
    obtain ⟨n,h1,h2,m⟩ := outer_light r h
    exact ⟨n,h1,h2,m.imp_right Or.inl⟩
  | @batch i S C Q K B T L j r cl link core ready tk ac ch tail ih =>
    have lo := (advance tail).1
    have ks := (prune_order (run_spec r).2.2.2.2.2).1
    have stay (x) (hx : x ∈ K) (n : x ∉ B \ T) (m : x.val ∉ L) : x ∈ U := by
      apply keep x (Finset.mem_sdiff.mp (ks hx)).1
      rw [List.map_append,List.mem_append,List.mem_append,
        List.mem_map_of_injective Subtype.val_injective,List.mem_map_of_injective Subtype.val_injective,Finset.mem_toList]
      exact fun h => h.elim (fun u => u.elim (fun m => (Finset.mem_sdiff.mp (ks hx)).2 (List.mem_toFinset.mpr m)) n) m
    have tu : T ⊆ U := by
      intro x h
      apply stay x (cl.1 (tk h)) (by simp [h])
      obtain ⟨R,eq,sr,_⟩ := journal tail
      rw [eq,List.mem_map_of_injective Subtype.val_injective]
      exact fun m => (Finset.mem_sdiff.mp (sr (List.mem_toFinset.mpr m))).2 (tk h)
    have rest := ih (by
      intro e he n
      obtain ⟨m,z⟩ := Finset.mem_sdiff.mp he
      exact stay e m (by simp [z]) n) (fun n l u => data n (by omega) (by omega))

    intro e he
    rcases List.mem_append.mp he with m|m
    · obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      rcases List.mem_append.mp h with h|h
      · obtain ⟨n,h1,h2,z⟩ := outer_light r h
        exact ⟨n,h1,by omega,z.imp_right Or.inl⟩
      obtain ⟨ha,hb,bp,bu,cap,wa,wb,ab,fu,tree,safe⟩ := data (i+C.length) (by omega) (by omega)
      obtain ⟨F,hf,loop,path,span⟩ := exterior_sync ext hn hp ha hb bp bu hd hs endA cap rank
        tree fu link core wa wb ab ready peak tk ch safe x (Finset.mem_toList.mp h)
      refine ⟨i+C.length,by omega,by omega,.inr (.inr ⟨F,hf,loop,?_,span⟩)⟩
      exact fun f h n => ⟨retain f (edgeSet_mono (lift_mono tu) (path f h n).1) (path f h n).2.1,(path f h n).2.2⟩
    obtain ⟨n,l,u,z⟩ := rest e m
    exact ⟨n,by omega,u,z⟩
end Blocks
end
end CoulombR3.Section2.Reduction

