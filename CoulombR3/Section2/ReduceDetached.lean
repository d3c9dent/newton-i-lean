import CoulombR3.Section2.ReduceReorient
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) detachedEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

def LocalPairs (K : Finset (Live D M)) :=
  (∀ u v, M.connectedComponentMk u ∈ active K → M.Reachable u v → u = v ∨ M.Adj u v) ∧
  (∀ u v t, M.connectedComponentMk u ∈ active K → M.Adj u v → M.Adj u t → v = t)

lemma local_ne (mt : LocalPairs K) (e : K) : left e.val ≠ right e.val := by
  intro q
  rcases mt.1 _ _ (al e).property (ConnectedComponent.exact q) with z|z
  · have a : D.Adj (ends e.val.val).1 (ends e.val.val).2 := by
      rw [← mem_edgeSet,ends_eq]; exact e.val.property.1
    exact a.ne z
  exact e.val.property.2 (by rw [← ends_eq e.val.val]; exact z)

lemma local_counts (sub : M ≤ D) (mt : LocalPairs K)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    {x : Live D M} (hx : x ∈ K) :
    let A := liftedComponent sub K (ends x.val).1
    A.verts.ncard ≤ 2*(active K).card ∧ K.card + 1 ≤ (active K).card + graphNullity A.coe := by
  intro A
  let P := M.connectedComponentMk
  let Z := pick '' (↑(active K) : Set M.ConnectedComponent)
  have z : Z ⊆ A.verts := by
    rintro _ ⟨v,hv,rfl⟩
    rw [show A = _ from rfl,active_lift sub link hx,pick_eq]
    exact hv
  have nz : Z.ncard = (active K).card := by
    rw [Set.ncard_image_of_injective _ (show Function.Injective (pick (M:=M)) from
      Function.LeftInverse.injective pick_eq),Set.ncard_coe_finset]
  let Y := A.verts \ Z
  have extra (u) (hu : u ∈ Y) : M.Adj u (pick (P u)) := by
    rcases mt.1 u _ ((active_lift sub link hx u).mp hu.1) (ConnectedComponent.exact (pick_eq (P u)).symm) with h|h
    · exact False.elim (hu.2 ⟨P u,(active_lift sub link hx u).mp hu.1,h.symm⟩)
    exact h
  have card : Y.ncard + Z.ncard = A.verts.ncard := by
    exact Set.ncard_sdiff_add_ncard_of_subset z
  have small : Y.ncard ≤ (active K).card := by
    have inj : Set.InjOn P Y := by
      intro u hu v hv eq
      have m := (extra u hu).symm
      rw [eq] at m
      exact mt.2 _ _ _ (by rw [pick_eq]; exact (active_lift sub link hx v).mp hv.1) m (extra v hv).symm
    rw [← Set.ncard_coe_finset,← inj.ncard_image]
    exact Set.ncard_le_ncard (Set.image_subset_iff.mpr fun u h => (active_lift sub link hx u).mp h.1)
  let g (u : V) := s(u,pick (P u))
  have inj : Set.InjOn g Y := by
    intro u hu v hv eq
    rcases Sym2.eq_iff.mp eq with a|a
    · exact a.1
    exact False.elim (hu.2 ⟨P v,(active_lift sub link hx v).mp hv.1,a.1.symm⟩)
  let F := (fun e : Live D M => e.val) '' (↑K : Set (Live D M))
  have le : F ∪ g '' Y ⊆ A.edgeSet := by
    rintro _ (⟨e,h,rfl⟩|⟨u,hu,rfl⟩)
    · change e.val ∈ A.edgeSet
      rw [← ends_eq e.val]
      exact (show A.Adj (ends e.val).1 (ends e.val).2 from
        ⟨active_color link hx (al ⟨e,h⟩),active_color link hx (ar ⟨e,h⟩),lift_adj h (ends_eq _)⟩)
    exact (show A.Adj u (pick (P u)) from
      ⟨hu.1,z ⟨P u,(active_lift sub link hx u).mp hu.1,rfl⟩,Or.inl (extra u hu)⟩)
  have dis : Disjoint F (g '' Y) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e,_,rfl⟩ ⟨u,hu,eq⟩
    change g u = e.val at eq
    exact e.property.2 (eq ▸ (show g u ∈ M.edgeSet from extra u hu))
  have n := Set.ncard_le_ncard le
  unfold F at n dis
  rw [Set.ncard_union_eq dis,Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset,inj.ncard_image] at n
  have con : A.Connected :=
    ⟨((liftGraph K).connectedComponentMk (ends x.val).1).connected_toSubgraph.coe⟩
  unfold graphNullity
  rw [coe_edgeSet_ncard,card_connectedComponent_eq_one_iff.mpr con.coe,Nat.card_coe_set_eq]
  omega

theorem local_bounds (sub : M ≤ D) (mt : LocalPairs K)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    (core : Core left right none K)
    {w : Sym2 V → ℝ} {a b : ℕ → ℝ} {i g : ℕ}
    (ready : Ready left right none K i (fun e => w e.val) a b)
    {N β δ : ℝ} (hn : 1 < N) (hb : 0 < β) (hu : β < 1) (hd : 0 < δ) (hs : δ < 1/10)
    (scale : b i = N^β) (fuse : ∀ u v, M.connectedComponentMk u ∈ active K → M.Adj u v → b i < w s(u,v))
    (tree : ∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β⌉₊+1 →
      ∏ e ∈ edges H, w e ≤ N^(1+δ))
    (rank : graphNullity D < g) (x : Live D M) (hx : x ∈ K) :
    let A := liftedComponent sub K (ends x.val).1
    A.edgeSet.ncard < size g β ∧ (w x.val ≤ b i → 2 ≤ graphNullity A.coe) := by
  intro A
  have con : A.Connected :=
    ⟨((liftGraph K).connectedComponentMk (ends x.val).1).connected_toSubgraph.coe⟩
  have ra := (embed_rank con).trans_lt ((rank_mono A.spanningCoe_le).trans_lt rank)
  obtain ⟨small,lo⟩ := local_counts sub mt link hx
  change A.verts.ncard ≤ _ at small
  change _ ≤ _ + graphNullity A.coe at lo
  have lower (v : active K) : 2 ≤ deg (al (K:=K)) ar v := by
    rw [active_deg]
    obtain ⟨e,he,t⟩ := active_iff.mp v.property
    exact core e he _ t (by simp)
  have ordinary (e : K) (l : deg (al (K:=K)) ar (al e) = 2)
      (r : deg (al (K:=K)) ar (ar e) = 2) : b i < w e.val.val := by
    rw [active_deg] at l r
    exact ready.2 e.val ⟨e.property,local_ne mt e,l,r,by simp⟩
  have hand' := hand (al (K:=K)) ar
  rw [Fintype.card_coe] at hand'
  have le : 2 * (active K).card ≤ 2*K.card := by
    rw [← hand']
    simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun v _ => lower v)
  let d := K.card + 1 - (active K).card
  have rd : d ≤ graphNullity A.coe := by unfold d; omega
  have count : Fintype.card K + 1 = Fintype.card (active K) + d := by
    simp only [Fintype.card_coe,d]
    omega
  constructor
  · let j : active K ↪ V := ⟨fun v => pick v.val,by
      intro v u h
      exact Subtype.ext ((show Function.Injective (pick (M:=M)) from
        Function.LeftInverse.injective pick_eq) h)⟩
    have go {u v} (m : M.connectedComponentMk u ∈ active K) (r : M.Reachable u v) :
        (above D w (N^β)).Reachable u v := by
      rcases mt.1 _ _ m r with eq|q
      · rw [eq]
      apply Adj.reachable
      rw [← mem_edgeSet,mem_above,← scale]
      exact ⟨sub q,fuse u v m q⟩
    have same (e : K) (l : good (al (K:=K)) ar none (al e)) (r : good (al (K:=K)) ar none (ar e)) :
        (above D w (N^β)).Reachable (j (al e)) (j (ar e)) := by
      have h := ordinary e l.2 r.2
      rw [scale] at h
      have t : (above D w (N^β)).Adj (ends e.val.val).1 (ends e.val.val).2 := by
        rw [← mem_edgeSet,ends_eq,mem_above]
        exact ⟨e.val.property.1,h⟩
      have l' : M.Reachable (j (al e)) (ends e.val.val).1 :=
        ConnectedComponent.exact (pick_eq (left e.val))
      have r' : M.Reachable (j (ar e)) (ends e.val.val).2 :=
        ConnectedComponent.exact (pick_eq (right e.val))
      exact (go (by change M.connectedComponentMk (pick (left e.val)) ∈ _; rw [pick_eq]; exact (al e).property) l').trans (t.reachable.trans (go (ar e).property r'.symm))
    have bound := heavy_blocks (al (K:=K)) ar none count (fun v _ => lower v)
      (fun v => le_trans (by decide : 1 ≤ 2) (lower v)) (active_link link)
      hn hb hd hs w j same tree
    rw [Fintype.card_coe] at bound
    have sz := lifted_size hb hu ra (show (active K).card ≤
      (6*graphNullity A.coe+1)*⌈2/β⌉₊ from bound.trans (by gcongr))
    have eq : graphNullity A.coe = A.edgeSet.ncard + 1 - A.verts.ncard := by
      unfold graphNullity
      rw [coe_edgeSet_ncard,card_connectedComponent_eq_one_iff.mpr con.coe,Nat.card_coe_set_eq]
    omega
  intro low
  by_contra! bad
  have two (v : active K) : deg (al (K:=K)) ar v = 2 := by
    by_contra n
    have lt := Finset.sum_lt_sum (s:=Finset.univ) (fun u _ => lower u)
      ⟨v,Finset.mem_univ _,lt_of_le_of_ne (lower v) (Ne.symm n)⟩
    rw [hand'] at lt
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul] at lt
    omega
  exact low.not_gt (ordinary ⟨x,hx⟩ (two _) (two _))

theorem local_sync (sub : M ≤ D) {w : Sym2 V → ℝ}
    {K T : Finset (Live D M)} {o : Option M.ConnectedComponent} {i k : ℕ}
    {a b : ℕ → ℝ} {ε : ℝ} {q : Sym2 V → ℝ → ℝ}
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    (safe : ¬ Test (· < ·) D q w k (a i) (b i) ε)
    (ready : Ready left right o K i (fun e => w e.val) a b)
    (fuse : ∀ u v, M.connectedComponentMk u ∈ active K → M.Adj u v → a i < w s(u,v))
    (ch : Chords K T w) (x : Live D M) (hx : x ∈ K \ T)
    (sz : (liftedComponent sub K (ends x.val).1).edgeSet.ncard ≤ k)
    (multi : w x.val ≤ b i →
      2 ≤ graphNullity (liftedComponent sub K (ends x.val).1).coe) :
    ∃ C : Finset (Sym2 V), ∃ he : x.val ∈ C, loopSet D C ∧
      (∀ f ∈ C, f ≠ x.val → f ∈ (liftGraph T).edgeSet ∧ w x.val ≤ w f) ∧
      cycleSpan q C ⟨x.val,he⟩ * w x.val ≤ ε := by
  let A := liftedComponent sub K (ends x.val).1
  have con : A.Connected :=
    ⟨((liftGraph K).connectedComponentMk (ends x.val).1).connected_toSubgraph.coe⟩
  have lo : ∀ f ∈ A.edgeSet, a i < w f := by
    intro f
    induction f using Sym2.inductionOn with
    | _ u v =>
      intro h
      have m : (liftGraph K).Adj u v := (show A.Adj u v from h).2.2
      rw [liftGraph,sup_adj,fromEdgeSet_adj] at m
      rcases m with m|⟨⟨e,he,eq⟩,_⟩
      · exact fuse u v (by
          have hv := (show A.Adj u v from h).1
          exact (active_lift sub link (Finset.mem_sdiff.mp hx).1 u).mp hv) m
      rw [← eq]
      exact ready.1 e he
  obtain ⟨uv,p,cyc,path⟩ := ch x hx
  let C := insert x.val p.edges.toFinset
  have he : x.val ∈ C := Finset.mem_insert_self ..
  have loop : loopSet D C := by
    apply loop_mono ((lift_mono (Finset.subset_univ K)).trans (original sub).le)
    exact ⟨_,_,cyc,by simp [C,ends_eq]⟩
  have incl : (↑C : Set _) ⊆ A.edgeSet := by
    intro f hf
    apply lifted_walk sub K _ (Walk.cons uv p) .rfl
    simpa [C,ends_eq] using hf
  have low : ∀ f ∈ C, w x.val ≤ w f := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact le_rfl
    exact (path f (List.mem_toFinset.mp hf)).2
  refine ⟨C,he,loop,?_,?_⟩
  · intro f hf ne
    exact path f (List.mem_toFinset.mp ((Finset.mem_insert.mp hf).resolve_left ne))
  have eq : cycleMinWeight w C ⟨_,he⟩ = w x.val :=
    le_antisymm (Finset.inf'_le w he) (Finset.le_inf' _ w low)
  by_contra! bad
  apply safe
  refine ⟨C,loop,⟨_,he⟩,by rw [eq]; exact bad,?_⟩
  rcases le_or_gt (w x.val) (b i) with h|h
  · exact .inr ⟨A,con,sz,multi h,incl,lo⟩
  have bound := Set.ncard_le_ncard incl
  rw [Set.ncard_coe_finset] at bound
  exact .inl ⟨bound.trans sz,fun f hf => h.trans_le (low f hf)⟩

end Blocks
end
end CoulombR3.Section2.Reduction

