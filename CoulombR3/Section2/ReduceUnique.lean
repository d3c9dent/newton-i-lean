import CoulombR3.Section2.ReduceSplice
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) uniqueEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

lemma rank_one_core (sub : M ≤ D) (mt : Matching M) (rank : graphNullity D = 1)
    {x : Live D M} (cyc : x.val ∈ cyclic D) (tree : (D.deleteEdges {x.val}).IsTree)
    {P} (p : Pruned left right none Finset.univ K P) (c : Core left right none K) :
    x ∈ K ∧ (∀ f ∈ K, f.val ∈ cyclic D) ∧ ∀ f ∈ K, Ordinary left right none K f := by
  have le := (lift_mono (Finset.subset_univ K)).trans (original sub).le
  have notree : ¬ (liftGraph K).IsAcyclic := by
    intro t
    have a := peel_lift p t
    rw [original sub] at a
    exact (Finset.mem_filter.mp cyc).2 (isAcyclic_iff_forall_isBridge.mp a x.property.1)
  have ac : (liftGraph (K.erase x)).IsAcyclic := by
    apply tree.isAcyclic.anti
    intro i j a
    have m := lift_erase K x a
    rw [deleteEdges_adj] at m ⊢
    exact ⟨le m.1,m.2⟩
  have hx : x ∈ K := by
    by_contra n
    rw [Finset.erase_eq_of_notMem n] at ac
    exact notree ac
  have sp := sparse_of_forest ac
  have all (e) (he : e ∈ K) : e.val ∈ cyclic D := by
    apply Finset.mem_filter.mpr
    refine ⟨(Set.Finite.mem_toFinset _).mpr e.property.1,?_⟩
    intro bridge
    by_cases eq : e = x
    · subst e; exact (Finset.mem_filter.mp cyc).2 bridge
    let f := color (K.erase e)
    have cross : f (left e) ≠ f (right e) := by
      intro same
      have r : (liftGraph (K.erase e)).Reachable (ends e.val).1 (ends e.val).2 :=
        ConnectedComponent.exact same
      rw [← ends_eq e.val] at bridge
      apply isBridge_iff.mp bridge
      exact r.mono (by
        intro u v a
        have m := lift_erase K e a
        rw [deleteEdges_adj] at m ⊢
        rw [ends_eq]
        exact ⟨le m.1,m.2⟩)
    have mx : f (left x) = f (right x) := mono_color _ (Finset.mem_erase.mpr ⟨Ne.symm eq,hx⟩)
    obtain ⟨z,t,n⟩ : ∃ z, meets left right f z e ∧ f (left x) ≠ z := by
      by_cases q : f (left x) = f (left e)
      · exact ⟨_,.inr rfl,by rw [q]; exact cross⟩
      exact ⟨_,.inl rfl,q⟩
    have u : (liftGraph ((K.erase e).erase x)).IsAcyclic :=
      ac.anti (lift_mono (by intro i h; simp at h ⊢; tauto))
    apply last_cut c he (sparse_of_forest u) f z (by simp) t cross
    · intro i hi m
      refine Finset.mem_erase.mpr ⟨?_,hi⟩
      rintro rfl
      exact n (m.elim id (fun h => mx.trans h))
    exact fun i hi => mono_color _ (Finset.mem_of_mem_erase hi)
  have b := sp (K.erase x) (active K) (Finset.Subset.refl _)
    ⟨_,(al (K:=K) ⟨x,hx⟩).property⟩ (fun e he =>
      ⟨(al (K:=K) ⟨e,Finset.mem_of_mem_erase he⟩).property,
       (ar (K:=K) ⟨e,Finset.mem_of_mem_erase he⟩).property⟩)
  rw [Finset.card_erase_of_mem hx] at b
  have low (v : active K) : 2 ≤ deg (al (K:=K)) ar v := by
    rw [active_deg]
    obtain ⟨f,m,t⟩ := active_iff.mp v.property
    exact c _ m _ t (by simp)
  have two (v : active K) : degAt left right K v.val = 2 := by
    rw [← active_deg]
    by_contra n
    have lt := Finset.sum_lt_sum (s:=Finset.univ) (fun u _ => low u)
      ⟨v,Finset.mem_univ _,lt_of_le_of_ne (low v) (Ne.symm n)⟩
    rw [hand] at lt
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul] at lt
    omega
  exact ⟨hx,all,fun e m => ⟨m,loop_free mt _,two (al ⟨e,m⟩),two (ar ⟨e,m⟩),by simp⟩⟩

lemma minimal_chord (sub : M ≤ D) (rank : graphNullity D = 1)
    {x : Live D M} (hx : x ∈ K) (cyc : x.val ∈ cyclic D)
    {w : Sym2 V → ℝ} (least : ∀ f ∈ cyclic D, w x.val ≤ w f)
    (bad : ¬ (liftGraph K).IsAcyclic) : Chords K (K.erase x) w := by
  obtain ⟨u,t,ct⟩ := not_isAcyclic_iff_exists_isCycle.mp bad
  have le := (lift_mono (Finset.subset_univ K)).trans (original sub).le
  have loop : loopSet (liftGraph K) t.edges.toFinset := ⟨u,t,ct,rfl⟩
  have hit : x.val ∈ cyclic (liftGraph K) :=
    cyclic_iff.mpr ⟨_,loop,by rwa [← unique_loop rank (loop_mono le loop)]⟩
  have n := (Finset.mem_filter.mp hit).2
  rw [← ends_eq x.val,isBridge_iff,not_not] at n
  let p := n.symm.some.toPath
  let inc := deleteEdges_le (G:=liftGraph K) {s((ends x.val).1,(ends x.val).2)}
  have a : (liftGraph K).Adj (ends x.val).1 (ends x.val).2 := lift_adj hx (ends_eq _)
  have miss : s((ends x.val).1,(ends x.val).2) ∉ p.val.edges := by
    intro m
    have z := p.val.edges_subset_edgeSet m
    rw [edgeSet_deleteEdges] at z
    exact z.2 rfl
  have cc := (Walk.cons_isCycle_iff (p.val.mapLe inc) a).mpr
    ⟨p.property.mapLe inc,by rwa [Walk.edges_mapLe_eq_edges]⟩
  intro e he
  have eq : e = x := by simp at he; grind
  subst e
  refine ⟨a,_,cc,?_⟩
  intro f hf
  have m := least f (cyclic_iff.mpr ⟨_,loop_mono le
    (show loopSet (liftGraph K) (Walk.cons a (p.val.mapLe inc)).edges.toFinset from
      ⟨_,_,cc,rfl⟩),List.mem_toFinset.mpr (List.mem_cons_of_mem _ hf)⟩)
  rw [Walk.edges_mapLe_eq_edges] at hf
  have z := p.val.edges_subset_edgeSet hf
  rw [edgeSet_deleteEdges,ends_eq] at z
  refine ⟨?_,m⟩
  by_cases hm : f ∈ M.edgeSet
  · exact edgeSet_mono (show M ≤ liftGraph (K.erase x) from le_sup_left) hm
  let y : Live D M := ⟨f,edgeSet_mono le z.1,hm⟩
  exact (lift_mem _ y).mpr (Finset.mem_erase.mpr
    ⟨fun eq => z.2 (congrArg Subtype.val eq),(lift_mem _ y).mp z.1⟩)

theorem rank_one_rule (sub : M ≤ D) (mt : Matching M) (rank : graphNullity D = 1)
    {x : Live D M} (cyc : x.val ∈ cyclic D) (tree : (D.deleteEdges {x.val}).IsTree)
    {w : Sym2 V → ℝ} (least : ∀ f ∈ cyclic D, w x.val ≤ w f)
    (a b : ℕ → ℝ) (i : ℕ) :
    ∃ P K, Pruned left right none (Finset.univ : Finset (Live D M)) K P ∧
      Core left right none K ∧ x ∈ K ∧
      ((∃ Q, Run left right none (fun e => w e.val) a b i K [x] Q ∅) ∨
      (Ready left right none K i (fun e => w e.val) a b ∧ Chords K (K.erase x) w ∧
       (liftGraph (K.erase x)).IsAcyclic)) := by
  obtain ⟨K,P,p,c⟩ := prune (left (D:=D) (M:=M)) right none Finset.univ
  obtain ⟨hx,all,ord⟩ := rank_one_core sub mt rank cyc tree p c
  have ac : (liftGraph (K.erase x)).IsAcyclic :=
    by
      apply tree.isAcyclic.anti
      intro u v h
      have m := lift_erase K x h
      rw [deleteEdges_adj] at m ⊢
      exact ⟨((lift_mono (Finset.subset_univ K)).trans (original sub).le) m.1,m.2⟩
  refine ⟨P,K,p,c,hx,?_⟩
  have step {J Q} (pr : Pruned left right none (K.erase x) J Q)
      (cj : Core left right none J)
      (f : Forced left right none K i (fun e => w e.val) a b x Q) :
      Run left right none (fun e => w e.val) a b i K [x] Q ∅ := by
    have eq : J = ∅ := by
      by_contra n
      exact (batch_nonempty (Finset.nonempty_iff_ne_empty.mpr n) cj
        (ac.anti (lift_mono (prune_order pr).1))).ne_empty (by simp)
    subst J
    rw [← List.append_nil Q]
    exact .next c f pr (.done cj ⟨by simp,by simp [Ordinary]⟩)
  by_cases l : w x.val ≤ a i
  · obtain ⟨J,Q,r,t⟩ := prune left right none (K.erase x)
    exact .inl ⟨_,step r t (.inl ⟨hx,l⟩)⟩
  have strong (e) (m : e ∈ K) := (lt_of_not_ge l).trans_le (least _ (all e m))
  by_cases b' : w x.val ≤ b i
  · obtain ⟨J,Q,f,g,t,u,v,z⟩ := orient_pair (ord x hx)
    rcases z with ⟨eq,r,n,_⟩|⟨ne,r⟩
    · exact .inl ⟨_,step r t (.inr ⟨strong,ord x hx,b',f,g,Q,u,v,.inl ⟨eq,rfl,n⟩⟩)⟩
    exact .inl ⟨_,step r t (.inr ⟨strong,ord x hx,b',f,g,Q,u,v,.inr ⟨ne,rfl⟩⟩)⟩
  refine .inr ⟨⟨strong,fun e o => (lt_of_not_ge b').trans_le (least _ (all e o.1))⟩,
    minimal_chord sub rank hx cyc least ?_,ac⟩
  intro t
  have z := peel_lift p t
  rw [original sub] at z
  exact (Finset.mem_filter.mp cyc).2 (isAcyclic_iff_forall_isBridge.mp z x.property.1)
end Blocks
end
end CoulombR3.Section2.Reduction



