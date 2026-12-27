import CoulombR3.Section2.ReduceActive
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) boundEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

theorem unrooted_bounds (sub : M ≤ D) (mt : Matching M)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    (core : Core left right none K)
    {w : Sym2 V → ℝ} {a b : ℕ → ℝ} {i g : ℕ}
    (ready : Ready left right none K i (fun e => w e.val) a b)
    {N β δ : ℝ} (hn : 1 < N) (hb : 0 < β) (hu : β < 1) (hd : 0 < δ) (hs : δ < 1/10)
    (scale : b i = N^β) (fuse : ∀ f ∈ M.edgeSet, b i < w f)
    (tree : ∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β⌉₊+1 →
      ∏ e ∈ edges H, w e ≤ N^(1+δ))
    (rank : graphNullity D < g) (x : Live D M) (hx : x ∈ K) :
    let A := liftedComponent sub K (ends x.val).1
    A.edgeSet.ncard < size g β ∧ (w x.val ≤ b i → 2 ≤ graphNullity A.coe) := by
  intro A
  have con : A.Connected :=
    ⟨((liftGraph K).connectedComponentMk (ends x.val).1).connected_toSubgraph.coe⟩
  have ra := (embed_rank con).trans_lt ((rank_mono A.spanningCoe_le).trans_lt rank)
  obtain ⟨small,lo⟩ := active_counts sub mt link hx
  change A.verts.ncard ≤ _ at small
  change _ ≤ _ + graphNullity A.coe at lo
  have lower (v : active K) : 2 ≤ deg (al (K:=K)) ar v := by
    rw [active_deg]
    obtain ⟨e,he,t⟩ := active_iff.mp v.property
    exact core e he _ t (by simp)
  have ordinary (e : K) (l : deg (al (K:=K)) ar (al e) = 2)
      (r : deg (al (K:=K)) ar (ar e) = 2) : b i < w e.val.val := by
    rw [active_deg] at l r
    exact ready.2 e.val ⟨e.property,loop_free mt _,l,r,by simp⟩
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
    have aboveM : M ≤ above D w (N^β) := by
      intro u v h
      rw [← mem_edgeSet,mem_above]
      exact  ⟨sub h,by rw [← scale]; exact fuse s(u,v) h⟩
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
      exact (l'.mono aboveM).trans (t.reachable.trans (r'.symm.mono aboveM))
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
theorem unrooted_sync (sub : M ≤ D) (mt : Matching M)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    (core : Core left right none K)
    {w : Sym2 V → ℝ} {a b : ℕ → ℝ} {i g : ℕ}
    (ready : Ready left right none K i (fun e => w e.val) a b)
    {N β δ ε : ℝ} (hn : 1 < N) (hb : 0 < β) (hu : β < 1) (hd : 0 < δ) (hs : δ < 1/10)
    (scale : b i = N^β) (ab : a i ≤ b i) (fuse : ∀ f ∈ M.edgeSet, b i < w f)
    (tree : ∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β⌉₊+1 →
      ∏ e ∈ edges H, w e ≤ N^(1+δ))
    (rank : graphNullity D < g) {q : Sym2 V → ℝ → ℝ}
    (safe : ¬ Test (· < ·) D q w (size g β) (a i) (b i) ε)
    {T : Finset (Live D M)} (ch : Chords K T w) (x : Live D M) (hx : x ∈ K \ T) :
    ∃ C : Finset (Sym2 V), ∃ he : x.val ∈ C, loopSet D C ∧
      (∀ f ∈ C, f ≠ x.val → f ∈ (liftGraph T).edgeSet ∧ w x.val ≤ w f) ∧
      cycleSpan q C ⟨x.val,he⟩ * w x.val ≤ ε := by
  obtain ⟨sz,multi⟩ := unrooted_bounds sub mt link core ready hn hb hu hd hs scale fuse tree
    rank x (Finset.mem_sdiff.mp hx).1
  exact batch_sync sub safe ready (fun e h => ab.trans_lt (fuse e h)) ch x hx sz.le multi
end Blocks
end
end CoulombR3.Section2.Reduction



