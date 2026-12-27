import CoulombR3.Section2.ReduceLift
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) liveEq' (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

lemma lift_mono {S K : Finset (Live D M)} (h : S ⊆ K) : liftGraph S ≤ liftGraph K := by
  intro x y a
  rw [liftGraph,sup_adj,fromEdgeSet_adj] at a ⊢
  rcases a with m|⟨⟨e,he,eq⟩,n⟩
  · exact .inl m
  exact .inr ⟨⟨e,h he,eq⟩,n⟩

lemma lift_mem (K : Finset (Live D M)) (e : Live D M) :
    e.val ∈ (liftGraph K).edgeSet ↔ e ∈ K := by
  have ne : (ends e.val).1 ≠ (ends e.val).2 := by
    have a : D.Adj (ends e.val).1 (ends e.val).2 := by
      rw [← mem_edgeSet,ends_eq]; exact e.property.1
    exact a.ne
  conv_lhs => rw [← ends_eq e.val,mem_edgeSet,liftGraph,sup_adj,fromEdgeSet_adj,← mem_edgeSet,ends_eq]
  simp only [e.property.2,false_or,Set.mem_image]
  exact ⟨fun ⟨⟨x,h,eq⟩,_⟩ => (Subtype.ext eq : x=e) ▸ h, fun h => ⟨⟨e,h,rfl⟩,ne⟩⟩

def Peak (D M : SimpleGraph V) (w : Sym2 V → ℝ) :=
  ∀ u v, M.Adj u v → ∀ x, D.Adj v x → s(v,x) ≠ s(u,v) → w s(v,x) < w s(u,v)

def Chords (K T : Finset (Live D M)) (w : Sym2 V → ℝ) :=
  ∀ e ∈ K \ T, 
                let u := (ends e.val).1
                let v := (ends e.val).2
                ∃ h : (liftGraph K).Adj u v, ∃ p : (liftGraph K).Walk v u,
                  (Walk.cons h p).IsCycle ∧
                  ∀ f ∈ p.edges, f ∈ (liftGraph T).edgeSet ∧ w e.val ≤ w f

def Protected (D M : SimpleGraph V) (w : Sym2 V → ℝ) : Prop :=
  ∀ u v, M.Adj u v → ∀ H : SimpleGraph V, M ≤ H → H ≤ D →
    s(u,v) ∈ (kruskalForest w (⊤ : H.Subgraph)).edgeSet

lemma protected_peak {w : Sym2 V → ℝ} (peak : Peak D M w) : Protected D M w := by
  intro u v h H sub le
  exact keeps_max w (A:=(⊤ : H.Subgraph)) (sub h) (fun x b => peak u v h x (le b))

lemma protected_priority {w : Sym2 V → ℝ} (ac : M.IsAcyclic)
    (hi : ∀ e ∈ M.edgeSet, ∀ f ∈ D.edgeSet, f ∉ M.edgeSet → w f < w e) :
    Protected D M w := by
  intro u v h H sub le
  by_contra miss
  obtain ⟨p,_,path⟩ := chord_path w (A:=(⊤ : H.Subgraph)) (u:=u) (v:=v) (sub h)
  have reach {x y} (q : H.Walk x y)
      (a : ∀ f ∈ q.edges, f ∈ (kruskalForest w (⊤ : H.Subgraph)).edgeSet ∧ w s(u,v) ≤ w f) :
      (M.deleteEdges {s(u,v)}).Reachable x y := by
    induction q with
    | nil => exact .rfl
    | @cons i j k adj q ih =>
      rw [Walk.edges_cons] at a
      obtain ⟨mem,b⟩ := a _ List.mem_cons_self
      have m : s(i,j) ∈ M.edgeSet := by
        by_contra no
        exact b.not_gt (hi _ h _ (le adj) no)
      have z : (M.deleteEdges {s(u,v)}).Adj i j := by
        rw [deleteEdges_adj]
        exact ⟨m,fun eq => miss (by rw [← (show s(i,j) = s(u,v) from eq)]; exact mem)⟩
      exact z.reachable.trans (ih (fun f hf => a f (List.mem_cons_of_mem _ hf)))
  exact isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp ac h) (reach p path).symm

theorem finish_protected (sub : M ≤ D) (w : Sym2 V → ℝ) (peak : Protected D M w)
    (K : Finset (Live D M)) : ∃ T ⊆ K, (liftGraph T).IsAcyclic ∧ Chords K T w := by
  let H := liftGraph K
  let F := kruskalForest w (⊤ : H.Subgraph)
  have le : H ≤ D := (lift_mono (Finset.subset_univ K)).trans (original sub).le
  have keep : M ≤ F.spanningCoe := by
    intro u v h
    exact peak u v h H le_sup_left le
  let T := K.filter fun e => e.val ∈ F.edgeSet
  have eq : liftGraph T = F.spanningCoe := by
    ext x y
    have q : s(x,y) ∈ F.edgeSet ↔ F.spanningCoe.Adj x y := Iff.rfl
    rw [liftGraph,sup_adj,fromEdgeSet_adj]
    constructor
    · rintro (m|⟨⟨e,h,eq⟩,_⟩)
      · exact keep m
      apply q.mp
      rw [← eq]; exact (Finset.mem_filter.mp h).2
    intro a
    by_cases m : M.Adj x y
    · exact .inl m
    have adj := F.adj_sub a
    let e : Live D M := ⟨s(x,y),le adj,m⟩
    exact .inr ⟨⟨e,Finset.mem_filter.mpr ⟨(lift_mem K e).mp adj,q.mpr a⟩,rfl⟩,a.ne⟩
  refine ⟨T,Finset.filter_subset ..,?_,?_⟩
  · rw [eq]
    have hv : F.verts = univ := kruskalFold_verts _ _
    let f : F.coe ≃g F.spanningCoe :=
      { toEquiv := ⟨Subtype.val,fun v => ⟨v,by rw [hv]; trivial⟩,fun _ => rfl,fun _ => rfl⟩
        map_rel_iff' := by intros; rfl }
    exact f.isAcyclic_iff.mp (kruskalForest_isAcyclic _ _)
  intro e he u v
  obtain ⟨m,n⟩ := Finset.mem_sdiff.mp he
  have uv : H.Adj u v := by
    rw [← mem_edgeSet,show s(u,v) = e.val from ends_eq _]
    exact (lift_mem K e).mpr m
  obtain ⟨p,hp,path⟩ := chord_path w (A:=(⊤ : H.Subgraph)) (u:=u) (v:=v) uv
  rw [show s(u,v) = e.val from ends_eq _] at path
  refine ⟨uv,p,(Walk.cons_isCycle_iff p uv).mpr ⟨hp,?_⟩,?_⟩
  · rw [show s(u,v) = e.val from ends_eq _]
    exact fun h => n (Finset.mem_filter.mpr ⟨m,(path _ h).1⟩)
  · rw [eq,Subgraph.edgeSet_spanningCoe]; exact path

theorem forest_protected (c : D.Connected) (sub : M ≤ D) (w : Sym2 V → ℝ) (peak : Protected D M w)
    (root : Option M.ConnectedComponent) (a b : ℕ → ℝ) (i : ℕ) :
    ∃ S P L Q K T, Pruned (left (M:=M) (D:=D)) right root Finset.univ S P ∧
      Run left right root (fun e : Live D M => w e.val) a b i S L Q K ∧
      T ⊆ K ∧ Chords K T w ∧
      let removed := L ++ (K \ T).toList
      let U := D.deleteEdges {e | e ∈ removed.map Subtype.val}
      removed.Nodup ∧ M ≤ U ∧ U.IsAcyclic ∧
      Pruned left right root (Finset.univ \ removed.toFinset) T (P++Q) ∧
      (restoreBridges D (removed.map Subtype.val)).IsTree := by
  obtain ⟨S,P,p,core⟩ := prune (left (D:=D) (M:=M)) right root Finset.univ
  obtain ⟨L,Q,K,run⟩ := execute left right root (fun e : Live D M => w e.val) a b i S core
  obtain ⟨T,tk,ac,ch⟩ := finish_protected sub w peak K
  obtain ⟨_,_,nd,_,mem,q⟩ := run_spec run
  refine ⟨S,P,L,Q,K,T,p,run,tk,ch,?_⟩
  intro removed U
  have ks := (prune_order q).1
  have subL : L.toFinset ⊆ S := fun x hx => mem x (List.mem_toFinset.mp hx)
  have all := prune_append p subL q
  have final : Pruned left right root (Finset.univ \ removed.toFinset) T (P++Q) := by
    have eq : Finset.univ \ removed.toFinset =
        (Finset.univ \ L.toFinset) \ (K \ T) := by ext; simp [removed]
    rw [eq]
    rw [← List.append_nil (P++Q)]
    apply prune_append all Finset.sdiff_subset
    rw [show K \ (K \ T) = T by ext x; simp; grind]
    exact .stop _
  have uu : liftGraph (Finset.univ \ removed.toFinset) = U := lift_delete sub removed
  have ua : U.IsAcyclic := uu ▸ peel_lift final ac
  refine ⟨?_,uu ▸ (show M ≤ liftGraph (Finset.univ \ removed.toFinset) from le_sup_left),
    ua,final,restoreBridges_isTree D c _ ua⟩
  apply List.nodup_append.mpr
  refine ⟨nd,Finset.nodup_toList _,?_⟩
  intro e he f h eq
  subst f
  have k := (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).1
  exact (Finset.mem_sdiff.mp (ks k)).2 (List.mem_toFinset.mpr he)

theorem finish (sub : M ≤ D) (w : Sym2 V → ℝ) (peak : Peak D M w)
    (K : Finset (Live D M)) : ∃ T ⊆ K, (liftGraph T).IsAcyclic ∧ Chords K T w := by
  exact finish_protected sub w (protected_peak peak) K

theorem forest (c : D.Connected) (sub : M ≤ D) (w : Sym2 V → ℝ) (peak : Peak D M w)
    (root : Option M.ConnectedComponent) (a b : ℕ → ℝ) (i : ℕ) :
    ∃ S P L Q K T, Pruned (left (M:=M) (D:=D)) right root Finset.univ S P ∧
      Run left right root (fun e : Live D M => w e.val) a b i S L Q K ∧
      T ⊆ K ∧ Chords K T w ∧
      let removed := L ++ (K \ T).toList
      let U := D.deleteEdges {e | e ∈ removed.map Subtype.val}
      removed.Nodup ∧ M ≤ U ∧ U.IsAcyclic ∧
      Pruned left right root (Finset.univ \ removed.toFinset) T (P++Q) ∧
      (restoreBridges D (removed.map Subtype.val)).IsTree := by
  exact forest_protected c sub w (protected_peak peak) root a b i
end Blocks

end
end CoulombR3.Section2.Reduction




