import CoulombR3.Section2.ReduceBound
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) indexedEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

lemma batch_nonempty {B T : Finset (Live D M)} (ne : B.Nonempty)
    (c : Core left right none B) (ac : (liftGraph T).IsAcyclic) : (B \ T).Nonempty := by
  by_contra h
  have sub : B ⊆ T := fun e he => Classical.byContradiction fun n =>
    h ⟨e,Finset.mem_sdiff.mpr ⟨he,n⟩⟩
  obtain ⟨e,he⟩ := ne
  have b := sparse_of_forest ac B (active B) sub ⟨_,(al (K:=B) ⟨e,he⟩).property⟩
    (fun f hf => ⟨(al (K:=B) ⟨f,hf⟩).property,(ar (K:=B) ⟨f,hf⟩).property⟩)
  have low (v : active B) : 2 ≤ deg (al (K:=B)) ar v := by
    rw [active_deg]
    obtain ⟨f,hf,t⟩ := active_iff.mp v.property
    exact c f hf _ t (by simp)
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => low v)
  rw [hand] at z
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul] at z
  omega

lemma run_light {S : Finset (Live D M)} {w : Sym2 V → ℝ} {a b : ℕ → ℝ}
    {i C Q} (r : Run left right none (fun e : Live D M => w e.val) a b i S C Q K)
    {x : Live D M} (h : x ∈ C) :
    ∃ n, i ≤ n ∧ n < i+C.length ∧ (w x.val ≤ a n ∨ w x.val ≤ b n) := by
  induction r with
  | done => simp at h
  | @next S i e J K P C Q c f _ _ ih =>
    rw [List.length_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨i,le_rfl,by omega,f.elim (fun u => .inl u.2) (fun u => .inr u.2.2.1)⟩
    obtain ⟨n,l,u,d⟩ := ih h
    exact ⟨n,by omega,by omega,d⟩

def Indexed (D F : SimpleGraph V) (w : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (a b ε : ℕ → ℝ) (i j : ℕ) (e : Sym2 V) :=
  ∃ n, i ≤ n ∧ n < j ∧ (w e ≤ a n ∨ w e ≤ b n ∨
    ∃ C : Finset (Sym2 V), ∃ he : e ∈ C, loopSet D C ∧
      (∀ f ∈ C, f ≠ e → f ∈ F.edgeSet ∧ w e ≤ w f) ∧
      cycleSpan q C ⟨e,he⟩ * w e ≤ ε n)

theorem indexed_trace (sub : M ≤ D) (mt : Matching M)
    {w : Sym2 V → ℝ} {a b β ε : ℕ → ℝ} {i j g : ℕ}
    {N δ : ℝ} (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1/10)
    (rank : graphNullity D < g) {q : Sym2 V → ℝ → ℝ}
    {S : Finset (Live D M)} {L : List (Sym2 V)}
    (s : Schedule D M none w a b i S L j)
    (U : Finset (Live D M)) (keep : ∀ e ∈ S, e.val ∉ L → e ∈ U)
    (data : ∀ n, i ≤ n → n < i+L.length →
      0 < β n ∧ β n < 1 ∧ b n = N^(β n) ∧ a n ≤ b n ∧
      (∀ f ∈ M.edgeSet, b n < w f) ∧
      (∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β n⌉₊+1 →
        ∏ e ∈ edges H, w e ≤ N^(1+δ)) ∧
      ¬ Test (· < ·) D q w (size g (β n)) (a n) (b n) (ε n)) :
    i ≤ j ∧ j ≤ i+L.length ∧ ∀ e ∈ L, Indexed D (liftGraph U) w q a b ε i j e := by
  induction s with
  | @stop i S C Q r =>
    refine ⟨by omega,by simp,?_⟩
    intro e he
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp he
    obtain ⟨n,h1,h2,m⟩ := run_light r h
    exact ⟨n,h1,h2,m.imp_right Or.inl⟩
  | @batch i S C Q K B T L j r cl link core ready tk ac ch tail ih =>
    have ne : B.Nonempty := ⟨link.choose,link.choose_spec.1⟩
    have pos := Finset.card_pos.mpr (batch_nonempty ne core ac)
    simp only [List.length_append,List.length_map,Finset.length_toList] at data ⊢
    have ks := (prune_order (run_spec r).2.2.2.2.2).1
    have stay (x) (hx : x ∈ K) (n : x ∉ B \ T) (m : x.val ∉ L) : x ∈ U := by
      apply keep x (Finset.mem_sdiff.mp (ks hx)).1
      rw [List.map_append,List.mem_append,List.mem_append,
        List.mem_map_of_injective Subtype.val_injective,List.mem_map_of_injective Subtype.val_injective,Finset.mem_toList]
      exact fun h => h.elim (fun u => u.elim (fun m => (Finset.mem_sdiff.mp (ks hx)).2 (List.mem_toFinset.mpr m)) n) m
    have tu : T ⊆ U := by
      intro x h
      apply stay x (cl.1 (tk h)) (by simp [h])
      obtain ⟨R,eq,_,sr,_⟩ := trace_forest (matching_acyclic mt) tail
      rw [eq,List.mem_map_of_injective Subtype.val_injective]
      exact fun m => (Finset.mem_sdiff.mp (sr (List.mem_toFinset.mpr m))).2 (tk h)
    obtain ⟨lo,hi,rest⟩ := ih (by
      intro e he n
      obtain ⟨m,z⟩ := Finset.mem_sdiff.mp he
      exact stay e m (by simp [z]) n) (fun n l u => data n (by omega) (by omega))
    refine ⟨by omega,by omega,?_⟩
    intro e he
    rcases List.mem_append.mp he with m|m
    · obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      rcases List.mem_append.mp h with h|h
      · obtain ⟨n,h1,h2,z⟩ := run_light r h
        exact ⟨n,h1,by omega,z.imp_right Or.inl⟩
      obtain ⟨hb,hu,sc,ab,fu,tree,safe⟩ := data (i+C.length) (by omega) (by omega)
      obtain ⟨F,hf,loop,path,span⟩ := unrooted_sync sub mt link core ready hn hb hu hd hs
        sc ab fu tree rank safe ch x (Finset.mem_toList.mp h)
      refine ⟨i+C.length,by omega,by omega,.inr (.inr ⟨F,hf,loop,?_,span⟩)⟩
      exact fun f h n => ⟨edgeSet_mono (lift_mono tu) (path f h n).1,(path f h n).2⟩
    obtain ⟨n,l,u,z⟩ := rest e m
    exact ⟨n,by omega,u,z⟩
theorem reduce_plain (c : D.Connected) (sub : M ≤ D) (mt : Matching M)
    {w : Sym2 V → ℝ} (peak : Peak D M w) {a b β ε : ℕ → ℝ} {g : ℕ}
    {N δ : ℝ} (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1/10)
    (rank : graphNullity D < g) {q : Sym2 V → ℝ → ℝ}
    (data : ∀ n, n < 2*g →
      0 < β n ∧ β n < 1 ∧ b n = N^(β n) ∧ a n ≤ b n ∧
      (∀ f ∈ M.edgeSet, b n < w f) ∧
      (∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β n⌉₊+1 →
        ∏ e ∈ edges H, w e ≤ N^(1+δ)) ∧
      ¬ Test (· < ·) D q w (size g (β n)) (a n) (b n) (ε n)) :
    ∃ L, Scheduled D M w none a b 0 L ∧ L.Nodup ∧ L.length < 2*g ∧
      M ≤ D.deleteEdges {e | e ∈ L} ∧ (D.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges D L).IsTree ∧
      ∃ j ≤ L.length, ∀ e ∈ L, Indexed D (D.deleteEdges {e | e ∈ L}) w q a b ε 0 j e := by
  obtain ⟨L,h,n,len,m,ac,t⟩ := scheduled_forest c sub w (protected_peak peak) none a b 0
  refine ⟨L,h,n,by omega,m,ac,t,?_⟩
  obtain ⟨S,P,j,_,s,_⟩ := h
  change Schedule D M none w a b 0 S L j at s
  obtain ⟨R,eq,_,_,_⟩ := trace_forest (matching_acyclic mt) s
  let U := Finset.univ \ R.toFinset
  have stay (e : Live D M) (_ : e ∈ S) (ne : e.val ∉ L) : e ∈ U := by
    rw [eq,List.mem_map_of_injective Subtype.val_injective] at ne
    simp [U,ne]
  obtain ⟨_,bound,all⟩ := indexed_trace sub mt hn hd hs rank s U stay
    (fun n _ u => data n (by omega))
  refine ⟨j,by omega,?_⟩
  have id : liftGraph U = D.deleteEdges {e | e ∈ L} := by rw [eq]; exact lift_delete sub R
  rwa [id] at all
end Blocks
end
end CoulombR3.Section2.Reduction


