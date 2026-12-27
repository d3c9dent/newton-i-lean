import CoulombR3.Section2.ReduceSelected
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}

local instance (priority := high) orderEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)
lemma prescribed_run (c : D.Connected) (sub : M ≤ D) (w : Sym2 V → ℝ)
    (peak : Peak D M w) (o : Option V) (a b : ℕ → ℝ) (i : ℕ)
    {e : Sym2 V} (cyc : e ∈ cyclic D) (free : e ∉ M.edgeSet) :
    ∃ L, Output (D.deleteEdges {e}) M w o a b i L ∧ (e::L).Nodup ∧
      (e::L).length < 2*graphNullity D ∧
      M ≤ D.deleteEdges {x | x ∈ e :: L} ∧ (D.deleteEdges {x | x ∈ e :: L}).IsAcyclic ∧
      (restoreBridges D (e::L)).IsTree ∧ e ∉ (restoreBridges D (e::L)).edgeSet := by
  have incl : M ≤ D.deleteEdges {e} := by
    intro x y h
    rw [deleteEdges_adj]
    refine ⟨sub h,fun eq => free ?_⟩
    rw [← (show s(x,y) = e from eq)]
    exact h
  have p : Peak (D.deleteEdges {e}) M w := fun u v m x h => peak u v m x (deleteEdges_le _ h)
  obtain ⟨L,h,n,k,m,ac,t⟩ := construct (prescribed c cyc []).1 incl w p o a b i
  obtain ⟨_,d,eq,out⟩ := prescribed c cyc L
  have del : D.deleteEdges {x | x ∈ e :: L} =
      (D.deleteEdges {e}).deleteEdges {x | x ∈ L} := by
    ext; simp
  refine ⟨L,h,List.nodup_cons.mpr ⟨?_,n⟩,by rw [List.length_cons]; omega,
    by rw [del]; exact m,by rw [del]; exact ac,by rw [eq]; exact t,out⟩
  obtain ⟨S,P,C,Q,K,T,_,_,_,_,hl,_⟩ := h
  rw [hl]
  intro a
  obtain ⟨f,_,fe⟩ := List.mem_map.mp a
  have z := f.property.1
  exact ((Set.ext_iff.mp (D.edgeSet_deleteEdges {e}) f.val).mp z).2 fe

lemma peak_protected {N lam : ℝ} (w : Sym2 V → ℝ)
    (heavy : ∀ e ∈ M.edgeSet, N^(2*lam) < w e) {e : Sym2 V}
    (small : w e ≤ N^(2*lam)) : e ∉ M.edgeSet := fun h => small.not_gt (heavy e h)

lemma heavy_omissions (sub : M ≤ D) {w : Sym2 V → ℝ} {o : Option V} {a b : ℕ → ℝ} {i : ℕ}
    {L : List (Sym2 V)} (h : Output D M w o a b i L) {B : ℝ}
    (small : ∀ j, a j ≤ B ∧ b j ≤ B)
    {e : Sym2 V} (mem : e ∈ L) (heavy : B < w e) :
    ∃ K T : Finset (Live D M), Chords K T w ∧
      (∃ f ∈ K \ T, f.val = e) ∧ liftGraph T ≤ D.deleteEdges {x | x ∈ L} := by
  obtain ⟨S,P,C,Q,K,T,p,run,tk,ch,rfl,hroot⟩ := h
  have light : ∀ x ∈ C, w x.val ≤ B := by
    clear mem tk ch p hroot
    induction run with
    | done => simp
    | @next S j y J K L D R _ f _ _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · rcases f with ⟨_,a⟩|⟨_,_,b,_⟩
        · exact a.trans (small j).1
        exact b.trans (small j).2
      exact ih x hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  refine ⟨K,T,ch,⟨f,?_,rfl⟩,?_⟩
  · rcases List.mem_append.mp hf with h|h
    · exact False.elim (heavy.not_ge (light f h))
    exact Finset.mem_toList.mp h
  · intro x y a
    rw [deleteEdges_adj]
    rw [liftGraph,sup_adj,fromEdgeSet_adj] at a
    rcases a with m|⟨⟨u,hu,eq⟩,_⟩
    · refine ⟨?_,?_⟩
      · exact sub m
      intro h
      obtain ⟨v,_,ev⟩ := List.mem_map.mp h
      exact v.property.2 (by rw [ev]; exact m)
    · have z := (prune_order (run_spec run).2.2.2.2.2).1 (tk hu)
      refine ⟨by rw [← mem_edgeSet,← eq]; exact u.property.1,?_⟩
      intro h
      obtain ⟨v,hv,ev⟩ := List.mem_map.mp h
      have same : v = u := Subtype.ext (ev.trans eq.symm)
      subst v
      rcases List.mem_append.mp hv with n|n
      · exact (Finset.mem_sdiff.mp z).2 (List.mem_toFinset.mpr n)
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp n)).2 hu
end Blocks

end
end CoulombR3.Section2.Reduction



