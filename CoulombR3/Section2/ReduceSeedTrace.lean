import CoulombR3.Section2.ReduceTrace
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M H : SimpleGraph V}

lemma scheduled_mem {w : Sym2 V → ℝ} {o : Option V} {a b : ℕ → ℝ} {i : ℕ}
    {L : List (Sym2 V)} (h : Scheduled D M w o a b i L) :
    ∀ e ∈ L, e ∈ D.edgeSet ∧ e ∉ M.edgeSet := by
  obtain ⟨S,P,j,hp,s,rest⟩ := h
  clear hp rest P
  generalize o.map M.connectedComponentMk = r at s
  induction s with
  | stop =>
    intro e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    exact x.property
  | batch _ _ _ _ _ _ _ _ _ ih =>
    intro e he
    rcases List.mem_append.mp he with m|m
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact x.property
    exact ih e m

lemma scheduled_prescribed (c : D.Connected) (sub : M ≤ D) (w : Sym2 V → ℝ)
    (peak : Peak D M w) (o : Option V) (a b : ℕ → ℝ) (i : ℕ)
    {e : Sym2 V} (cyc : e ∈ cyclic D) (free : e ∉ M.edgeSet) :
    ∃ L, Scheduled (D.deleteEdges {e}) M w o a b i L ∧ (e::L).Nodup ∧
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
  obtain ⟨L,h,n,k,m,ac,t⟩ := scheduled_forest (prescribed c cyc []).1 incl w (protected_peak p) o a b i
  obtain ⟨_,d,eq,out⟩ := prescribed c cyc L
  have del : D.deleteEdges {x | x ∈ e :: L} =
      (D.deleteEdges {e}).deleteEdges {x | x ∈ L} := by
    ext; simp
  refine ⟨L,h,List.nodup_cons.mpr ⟨?_,n⟩,by rw [List.length_cons]; omega,
    by rw [del]; exact m,by rw [del]; exact ac,by rw [eq]; exact t,out⟩

  intro he
  have u := (scheduled_mem h e he).1
  rw [edgeSet_deleteEdges] at u
  exact u.2 rfl

theorem scheduled_stages {A : SimpleGraph V} (hc : H.Connected) (ae : A ≤ H)
    (ms : M ≤ H) (m : Matching M) (sep : ∀ x y z, M.Adj x y → ¬ A.Adj x z)
    (Y : List (Sym2 V)) (dy : Y.Nodup) (inside : ∀ e ∈ Y, e ∈ A.edgeSet)
    (ac : (A.deleteEdges {e | e ∈ Y}).IsAcyclic)
    (bound : Y.length ≤ 2*graphNullity A)
    (w : Sym2 V → ℝ) (o : V) (a b : ℕ → ℝ) :
    let T := restoreBridges A Y
    let D := H.deleteEdges (A.edgeSet \ T.edgeSet)
    ∃ X, Scheduled D (T ⊔ M) (priority (T ⊔ M) w) (some o) a b 0 X ∧
      (∀ e ∈ X, e ∉ A.edgeSet) ∧ (X++Y).Nodup ∧ (X++Y).length ≤ 2*graphNullity H ∧
      M ≤ H.deleteEdges {e | e ∈ X++Y} ∧
      (H.deleteEdges {e | e ∈ X++Y}).IsAcyclic ∧
      (restoreBridges H (X++Y)).IsTree ∧ T ≤ restoreBridges H (X++Y) ∧
      restoreBridges H (X++Y) ⊓ A = T := by
  intro T D
  obtain ⟨dc,td,cover,ranks⟩ := remove_internal hc ae Y ac
  have ta : T ≤ A := restoreBridges_le ..
  have md : M ≤ D := by
    intro u v h
    rw [deleteEdges_adj]
    exact ⟨ms h,fun bad => sep _ _ _ h bad.1⟩
  have prot := priority_protected D (T ⊔ M)
    (disjoint_forest (restoreBridges_isAcyclic_and_reachable A Y ac).1 m
      (fun x y z h t => sep x y z h (ta t))) w
  obtain ⟨X,h,dx,bx,keep,forest,tree⟩ :=
    scheduled_forest dc (sup_le td md) _ prot (some o) a b 0
  have outer (e) (he : e ∈ X) : e ∈ D.edgeSet ∧ e ∉ A.edgeSet := by
    obtain ⟨p,q⟩ := scheduled_mem h e he
    refine ⟨p,fun z => q ?_⟩
    change e ∈ D.edgeSet at p
    unfold D at p
    rw [edgeSet_deleteEdges] at p
    exact edgeSet_mono (show T ≤ T ⊔ M from le_sup_left) (by
      by_contra no
      exact p.2 ⟨z,no⟩)
  have pres : T ≤ restoreBridges D X := le_sup_left.trans (keep.trans (survive D X))
  have incl : D ≤ H := deleteEdges_le _
  obtain ⟨acyc,eq⟩ := glue hc incl ae cover X Y outer inside dx dy pres tree forest
    ((survive A Y).trans td)
  refine ⟨X,h,fun e he => (outer e he).2,?_,?_,?_,acyc,by rw [eq]; exact tree,
    by rw [eq]; exact pres,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨dx,dy,?_⟩
    intro e he f hf ef
    subst f; exact (outer _ he).2 (inside _ hf)
  · rw [List.length_append]
    change X.length ≤ 2*graphNullity D at bx
    change graphNullity D + graphNullity A = graphNullity H at ranks
    omega
  · intro x y q
    rw [deleteEdges_adj]
    refine ⟨ms q,?_⟩
    intro hit
    rcases List.mem_append.mp hit with ex|ey
    · exact (scheduled_mem h _ ex).2 (Or.inr q)
    exact sep _ _ _ q (inside _ ey)
  · rw [eq]
    refine le_antisymm ?_ (le_inf pres ta)
    intro u v hv
    have z := (restoreBridges_le D X) hv.1
    rw [deleteEdges_adj] at z
    by_contra no
    exact z.2 ⟨hv.2,no⟩

def ScheduledInternal (H M : SimpleGraph V) (w : Sym2 V → ℝ) (a b : ℕ → ℝ)
    (i : ℕ) (p : Option (Sym2 V)) (Y : List (Sym2 V)) :=
  match p with
  | some e => ∃ L, Y = e::L ∧ Scheduled (H.deleteEdges {e}) M w none a b i L ∧
      e ∉ (restoreBridges H Y).edgeSet
  | none => if graphNullity H = 1 then
      ∃ e ∈ cyclic H, Y = [e] ∧ ∀ f ∈ cyclic H, w e ≤ w f
    else Scheduled H M w none a b i Y

theorem scheduled_internal (c : H.Connected) (sub : M ≤ H) (w : Sym2 V → ℝ)
    (peak : Peak H M w) (a b : ℕ → ℝ) (i : ℕ) (p : Option (Sym2 V))
    (pr : ∀ e, p = some e → e ∈ cyclic H ∧ e ∉ M.edgeSet) :
    ∃ Y, ScheduledInternal H M w a b i p Y ∧ Y.Nodup ∧
      (∀ e ∈ Y, e ∈ H.edgeSet ∧ e ∉ M.edgeSet) ∧
      (H.deleteEdges {e | e ∈ Y}).IsAcyclic ∧ Y.length ≤ 2*graphNullity H := by
  cases p with
  | some e =>
    obtain ⟨cyc,no⟩ := pr e rfl
    obtain ⟨L,r,n,k,_,ac,_,miss⟩ := scheduled_prescribed c sub w peak none a b i cyc no
    refine ⟨e::L,⟨L,rfl,r,miss⟩,n,?_,ac,k.le⟩
    intro f h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp cyc).1,no⟩
    have z := scheduled_mem r f h
    exact ⟨edgeSet_mono (deleteEdges_le _) z.1,z.2⟩
  | none =>
    by_cases rank : graphNullity H = 1
    · let F := (Set.toFinite M.edgeSet).toFinset
      obtain ⟨e,cyc,no,minimal,t,_,_⟩ := rank_one c rank w F
        (fun u v h _ => peak u v ((Set.Finite.mem_toFinset _).mp h))
      refine ⟨[e],?_,by simp,?_,?_,by simp [rank]⟩
      · simp only [ScheduledInternal,if_pos rank]
        exact ⟨e,cyc,rfl,minimal⟩
      · intro f hf
        obtain rfl := List.mem_singleton.mp hf
        exact ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp cyc).1,
          fun he => no ((Set.Finite.mem_toFinset _).mpr he)⟩
      · simpa using t.isAcyclic
    obtain ⟨Y,r,n,k,_,ac,_⟩ := scheduled_forest c sub w (protected_peak peak) none a b i
    exact ⟨Y,by simpa [ScheduledInternal,rank] using r,n,scheduled_mem r,ac,k⟩


theorem scheduled_seed (hc : G.Connected) (ca : A.Connected) (o : A.verts)
    (ms : M ≤ G) (m : Matching M) (sep : ∀ x y, M.Adj x y → x ∉ A.verts)
    (I : SimpleGraph A.verts) (isub : I ≤ A.coe)
    (w : Sym2 V → ℝ) (a b : ℕ → ℝ)
    (peak : Peak A.coe I (w ∘ embedEdge A))
    (p : Option (Sym2 A.verts))
    (pr : ∀ e, p = some e → e ∈ cyclic A.coe ∧ e ∉ I.edgeSet) :
    ∃ X Y, ScheduledInternal A.coe I (w ∘ embedEdge A) a b (2*graphNullity G) p Y ∧
      let Z := Y.map (embedEdge A)
      let T := restoreBridges A.spanningCoe Z
      let D := G.deleteEdges (A.spanningCoe.edgeSet \ T.edgeSet)
      let L := X ++ Z
      Scheduled D (T ⊔ M) (priority (T ⊔ M) w) (some o.val) a b 0 X ∧
      (∀ e ∈ X, e ∉ A.edgeSet) ∧ L.Nodup ∧ L.length ≤ 2*graphNullity G ∧
      M ≤ G.deleteEdges {e | e ∈ L} ∧
      (∀ e ∈ I.edgeSet, embedEdge A e ∈ (G.deleteEdges {e | e ∈ L}).edgeSet) ∧
      (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧ (restoreBridges G L).IsTree ∧
      restoreBridges G L ⊓ A.spanningCoe = T ∧
      let F := D.deleteEdges {e | e ∈ X}
      let U := G.deleteEdges {e | e ∈ L}
      let J := A.spanningCoe.deleteEdges {e | e ∈ Z}
      ∃ outer, Assignment F outer ∧
        ∀ inner, Assignment J inner →
        ∃ z, Assignment U z ∧ (∀ x ∈ A.verts, z x = inner x) ∧
        (∀ x y, U.Reachable x y → y ∈ A.verts → z x ∈ A.verts) ∧
        (∀ e ∉ A.edgeSet, ∀ x, (F.deleteEdges {e}).Reachable (outer x) x →
          (U.deleteEdges {e}).Reachable (z x) x) ∧
        ∀ e, ∀ x ∈ A.verts, (J.deleteEdges {e}).Reachable (inner x) x →
          (U.deleteEdges {e}).Reachable (z x) x := by
  obtain ⟨Y,pat,nd,mem,ac,sz⟩ := scheduled_internal ca.coe isub (w ∘ embedEdge A)
    peak a b (2*graphNullity G) p pr
  let Z := Y.map (embedEdge A)
  have len : Z.length ≤ 2*graphNullity A.spanningCoe := by
    unfold Z; rw [List.length_map]
    exact sz.trans (Nat.mul_le_mul_left _ (embed_rank ca))
  have ins (e) (he : e ∈ Z) : e ∈ A.spanningCoe.edgeSet := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    rw [Subgraph.edgeSet_spanningCoe]
    have u := (mem f hf).1
    rw [Subgraph.edgeSet_coe] at u
    exact u
  obtain ⟨X,out,ext,nod,cnt,keep,acy,t,inc,ident⟩ := scheduled_stages hc A.spanningCoe_le ms m
    (fun x y z h m => sep x y h (A.edge_vert m)) Z (nd.map (embed_inj A)) ins
    (embed_acyclic A Y ac) len w o.val a b
  refine ⟨X,Y,pat,out,ext,nod,cnt,keep,?_,acy,t,ident,?_⟩
  case refine_2 =>
    obtain ⟨_,_,_,_,_,outer,ho,fix⟩ := out
    refine ⟨outer,ho,fun inner hi => seed_orientation ca X Z ext ins
      (embed_acyclic A Y ac) acy inc outer inner ho ?_ hi⟩
    intro x hx
    have r : A.spanningCoe.Reachable x o.val :=
      (ca.coe.preconnected ⟨x,hx⟩ o).map (⟨Subtype.val,fun h => h⟩ : A.coe →g A.spanningCoe)
    have rr := ((restoreBridges_isAcyclic_and_reachable A.spanningCoe Z
      (embed_acyclic A Y ac)).2 x o.val).mpr r
    have subT : restoreBridges A.spanningCoe Z ≤
        (G.deleteEdges (A.spanningCoe.edgeSet \ (restoreBridges A.spanningCoe Z).edgeSet)).deleteEdges
          {e | e ∈ X} := by
      intro u v h
      have m := restoreBridges_le A.spanningCoe Z h
      rw [deleteEdges_adj,deleteEdges_adj]
      exact ⟨⟨A.adj_sub m,fun n => n.2 h⟩,fun n => ext _ n m⟩
    rw [ho.2 _ _ (rr.mono subT),fix _ rfl]
    exact o.property
  intro e he
  have u := edgeSet_mono isub he
  rw [Subgraph.edgeSet_coe] at u
  have memA : embedEdge A e ∈ A.spanningCoe.edgeSet := u
  rw [edgeSet_deleteEdges]
  refine ⟨A.edgeSet_subset u,?_⟩
  intro h
  rcases List.mem_append.mp h with x|y
  · exact ext _ x memA
  exact (mem e ((List.mem_map_of_injective (embed_inj A)).mp y)).2 he


end Blocks
end
end CoulombR3.Section2.Reduction


