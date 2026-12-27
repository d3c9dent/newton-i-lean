import CoulombR3.Section2.ReduceOrder
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) actualEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

theorem heavy_sync (sub : M ≤ D) {w : Sym2 V → ℝ} {o : Option V} {a b : ℕ → ℝ} {i : ℕ}
    {L : List (Sym2 V)} (h : Output D M w o a b i L) {B : ℝ}
    (small : ∀ j, a j ≤ B ∧ b j ≤ B)
    {e : Sym2 V} (mem : e ∈ L) (heavy : B < w e)
    {k : ℕ} {N ζ δ α ε : ℝ} (hn : 1 < N) (hz : 0 < ζ) (hd : -1 < δ)
    (hk : 1+δ ≤ ((k-1:ℕ):ℝ)*ζ) (hb : N^ζ ≤ B)
    (tree : ∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ k →
      ∏ f ∈ (Set.toFinite H.edgeSet).toFinset, w f ≤ N^(1+δ))
    {q : Sym2 V → ℝ → ℝ} (safe : ¬ Test (· < ·) D q w k α (N^ζ) ε) :
    ∃ C : Finset (Sym2 V), ∃ he : e ∈ C, loopSet D C ∧
      (∀ f ∈ C, f ≠ e → f ∈ (D.deleteEdges {x | x ∈ L}).edgeSet ∧ w e ≤ w f) ∧
      cycleSpan q C ⟨e,he⟩ * w e ≤ ε := by
  obtain ⟨K,T,ch,⟨x,hx,rfl⟩,incl⟩ := heavy_omissions sub h small mem heavy
  obtain ⟨uv,p,cyc,path⟩ := ch x hx
  let C := insert x.val p.edges.toFinset
  have he : x.val ∈ C := Finset.mem_insert_self ..
  have loop : loopSet D C := by
    apply loop_mono ((lift_mono (Finset.subset_univ K)).trans (original sub).le)
    exact ⟨_,_,cyc,by simp [C,ends_eq]⟩
  have low : ∀ f ∈ C, w x.val ≤ w f := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact le_rfl
    exact (path f (List.mem_toFinset.mp hf)).2
  refine ⟨C,he,loop,?_,?_⟩
  · intro f hf ne
    exact ⟨edgeSet_mono incl (path f (List.mem_toFinset.mp
      ((Finset.mem_insert.mp hf).resolve_left ne))).1,low f hf⟩
  have hi : ∀ f ∈ C, N^ζ < w f := fun f hf => (hb.trans_lt heavy).trans_le (low f hf)
  have eq : cycleMinWeight w C ⟨_,he⟩ = w x.val :=
    le_antisymm (Finset.inf'_le w he) (Finset.le_inf' _ w low)
  by_contra! bad
  exact safe ⟨C,loop,⟨_,he⟩,by rw [eq]; exact bad,
    .inl ⟨(loop_small hn hz hd hk w tree C loop hi).le,hi⟩⟩
end Blocks
end
end CoulombR3.Section2.Reduction

