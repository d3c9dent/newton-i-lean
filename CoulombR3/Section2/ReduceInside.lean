import CoulombR3.Section2.ReducePull
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) insideEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

variable {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g i : ℕ}
    {N δ : ℝ} {a b β ε : ℕ → ℝ}

theorem internal_indexed (sub : M ≤ D) (mt : Matching M)
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1/10) (rank : graphNullity D < g)
    {p : Option (Sym2 V)} {Y : List (Sym2 V)}
    (free : ∀ e, p = some e → e ∉ M.edgeSet)
    (pat : ScheduledInternal D M w a b i p Y)
    (data : ∀ n, i ≤ n → n < i+Y.length →
      0 < β n ∧ β n < 1 ∧ b n = N^(β n) ∧ a n ≤ b n ∧
      (∀ e ∈ M.edgeSet, b n < w e) ∧ ScaleData D w q g N δ (β n) (a n) (b n) (ε n)) :
    ∀ e ∈ Y, p ≠ some e →
      Indexed D (D.deleteEdges {e | e ∈ Y}) w q a b ε i (i+Y.length) e := by
  have go {H : SimpleGraph V} (le : H ≤ D) (mh : M ≤ H)
      {L} (s : Scheduled H M w none a b i L) (len : L.length ≤ Y.length)
      (eq : H.deleteEdges {e | e ∈ L} = D.deleteEdges {e | e ∈ Y}) :
      ∀ e ∈ L, Indexed D (D.deleteEdges {e | e ∈ Y}) w q a b ε i (i+Y.length) e := by
    obtain ⟨S,P,j,_,r,_⟩ := s
    change Schedule H M none w a b i S L j at r
    obtain ⟨R,er,_⟩ := journal r
    have stay (e : Live H M) (_ : e ∈ S) (n : e.val ∉ L) : e ∈ remaining R := by
      rw [er,List.mem_map_of_injective Subtype.val_injective] at n
      simp [remaining,n]
    obtain ⟨_,bound,all⟩ := indexed_trace (β:=β) (ε:=ε) (q:=q) mh mt hn hd hs
      ((rank_mono le).trans_lt rank) r _ stay (by
        intro n lo hi
        obtain ⟨u,v,t,z,f,sc⟩ := data n lo (by omega)
        exact ⟨u,v,t,z,f,(scale_sub sc le).1,(scale_sub sc le).2⟩)
    rw [remaining_eq mh,← er,eq] at all
    intro e m
    obtain ⟨n,u,v,t⟩ := all e m
    refine ⟨n,u,by omega,?_⟩
    rcases t with h|h|⟨C,he,l,z,k⟩
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr ⟨C,he,loop_mono le l,z,k⟩)
  cases p with
  | some x =>
    obtain ⟨L,rfl,r,_⟩ := pat
    have mh : M ≤ D.deleteEdges {x} := by
      intro u v h
      rw [deleteEdges_adj]
      exact ⟨sub h,fun eq => free _ rfl ((show s(u,v) = x from eq) ▸
        (show s(u,v) ∈ M.edgeSet from h))⟩
    have z := go (deleteEdges_le _) mh r (by simp) (by ext; simp)
    intro e m n
    exact z e ((List.mem_cons.mp m).resolve_left (fun h => n (congrArg some h.symm)))
  | none =>
    by_cases he : graphNullity D = 1
    · simp only [ScheduledInternal,he,ite_true] at pat
      obtain ⟨x,m,rfl,least⟩ := pat
      obtain ⟨hb,hu,t,_,_,sc⟩ := data i le_rfl (by simp)
      intro e u _
      obtain rfl := List.mem_singleton.mp u
      simpa using minimum_indexed hn hd hs hb hu t sc he rank m least
    simp only [ScheduledInternal,he,ite_false] at pat
    exact fun e m _ => go le_rfl sub pat le_rfl rfl e m

theorem embed_indexed {U : SimpleGraph V} {e : Sym2 A.verts} {F : SimpleGraph A.verts}
    {j : ℕ} (inc : ∀ f ∈ F.edgeSet, embedEdge A f ∈ U.edgeSet)
    (h : Indexed A.coe F (w ∘ embedEdge A) (q ∘ embedEdge A) a b ε i j e) :
    Indexed G U w q a b ε i j (embedEdge A e) := by
  obtain ⟨n,l,u,t⟩ := h
  refine ⟨n,l,u,?_⟩
  rcases t with h|h|⟨C,he,loop,path,span⟩
  · exact .inl h
  · exact .inr (.inl h)
  refine .inr (.inr ⟨_,Finset.mem_image_of_mem (embedEdge A) he,loop_embed loop,?_,?_⟩)
  · intro f m ne
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp m
    have p := path g hg (fun eq => ne (congrArg _ eq))
    exact ⟨inc g p.1,p.2⟩
  rw [embed_span q C ⟨e,he⟩]
  exact span
end Blocks
end
end CoulombR3.Section2.Reduction

