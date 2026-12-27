import CoulombR3.Section2.RankPaper

namespace CoulombR3.Section2
open scoped Classical
namespace Allocation
noncomputable section
variable {V S : Type*} [Fintype V] {G : SimpleGraph V}

def edges (H : ConnStampedSubgraph G S) := H.1.sub.edgeSet.toFinset
theorem sub {H J : ConnStampedSubgraph G S} (h : J.1 ≤ H.1) : edges J ⊆ edges H := by
  intro e he
  simp only [edges,Set.mem_toFinset] at he ⊢
  exact SimpleGraph.Subgraph.edgeSet_mono h.1 he

variable {ι : Type} [Fintype ι] {H : ConnStampedSubgraph G S} {p : ℕ} {J : ι → ConnStampedSubgraph G S}
theorem count (h : IsExactCover H p J) {e : Sym2 V} (he : e ∈ edges H) :
    (Finset.univ.filter fun i => e ∈ edges (J i)).card = p := by
  simpa [edges,Nat.card_eq_fintype_card,Fintype.card_subtype] using
    h.2.2 e (by simpa [edges] using he)

def edgeProduct (w : Sym2 V → Option S → ℝ) (H : ConnStampedSubgraph G S) :=
  ∏ e ∈ edges H, w e (H.1.stamp e)

theorem exact_product (h : IsExactCover H p J) (w : Sym2 V → Option S → ℝ) :
    edgeProduct w H ^ p = ∏ i, edgeProduct w (J i) := by
  have eq (i : ι) : edgeProduct w (J i) =
      ∏ e ∈ edges H, if e ∈ edges (J i) then w e (H.1.stamp e) else 1 := by
    rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (sub (h.1 i))]
    apply Finset.prod_congr rfl
    intro e he
    rw [(h.1 i).2 e (((J i).1.stamp_support e).mpr (by simpa [edges] using he))]
  simp_rw [eq]
  rw [Finset.prod_comm,edgeProduct,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro e he
  rw [← Finset.prod_filter,Finset.prod_const,count h he]

def Allocated (F : ConnStampedSubgraph G S → ℝ) : Prop :=
  ∀ H, ∃ a : Sym2 V → ℝ, (∀ e ∈ edges H, 0 ≤ a e) ∧
    F H = ∑ e ∈ edges H, a e ∧ ∀ J : ConnStampedSubgraph G S, J.1 ≤ H.1 → F J ≤ ∑ e ∈ edges J, a e

theorem allocation_sum {F : ConnStampedSubgraph G S → ℝ} (hf : Allocated F) (h : IsExactCover H p J) :
    ∑ i, F (J i) ≤ p * F H := by
  obtain ⟨a,_,ha,hj⟩ := hf H
  apply le_trans (Finset.sum_le_sum fun i _ => hj (J i) (h.1 i))
  have eq (i : ι) : ∑ e ∈ edges (J i), a e =
      ∑ e ∈ edges H, if e ∈ edges (J i) then a e else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (sub (h.1 i))]
  simp_rw [eq]
  rw [Finset.sum_comm,ha,Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.sum_filter,Finset.sum_const,count h he,nsmul_eq_mul]

theorem penalty {F Q : ConnStampedSubgraph G S → ℝ} (hf : Allocated F) (hq : PaperCover Q)
    (hn : ∀ H, 0 ≤ Q H) : PaperCover (fun H => Q H * Real.exp (-F H)) := by
  intro ι _ H p J he hp h
  rw [mul_pow,Finset.prod_mul_distrib,← Real.exp_natCast_mul,← Real.exp_sum,Finset.sum_neg_distrib,mul_neg]
  exact mul_le_mul (hq H p J he hp h) (Real.exp_le_exp.mpr (neg_le_neg (allocation_sum hf h)))
    (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => hn _)

theorem cutoff [Fintype S] {Q : ConnStampedSubgraph G S → ℝ} (hq : PaperCover Q) (hn : ∀ H, 0 ≤ Q H) (n : ℕ) :
    PaperCover (fun H => if edgeCount H.1 ≤ n then Q H else 0) := by
  intro ι _ H p J he hp h
  dsimp only
  by_cases hh : edgeCount H.1 ≤ n
  · have hx (i) := (edgeCount_le_of_le (h.1 i)).trans hh
    simp only [ite_eq_left hh,ite_eq_left (hx _)]
    exact hq H p J he hp h
  rw [ite_eq_right hh,zero_pow (by omega : p ≠ 0)]
  exact Finset.prod_nonneg fun i _ => by split; exact hn _; exact le_rfl

theorem add {F D : ConnStampedSubgraph G S → ℝ} (hf : Allocated F) (hd : Allocated D) :
    Allocated (fun H => F H + D H) := by
  intro H
  obtain ⟨a,ha,ea,sa⟩ := hf H
  obtain ⟨b,hb,eb,sb⟩ := hd H
  refine ⟨fun e => a e + b e,fun e he => add_nonneg (ha e he) (hb e he),?_,?_⟩
  · simp only [Finset.sum_add_distrib,ea,eb]
  intro J h
  rw [Finset.sum_add_distrib]
  exact add_le_add (sa J h) (sb J h)

theorem product_penalty_cutoff [Fintype S] (w : Sym2 V → Option S → ℝ)
    (hw : ∀ e l, 0 ≤ w e l) {F : ConnStampedSubgraph G S → ℝ} (hf : Allocated F) (n : ℕ) :
    PaperCover (fun H => if edgeCount H.1 ≤ n then edgeProduct w H * Real.exp (-F H) else 0) := by
  have hn (H : ConnStampedSubgraph G S) : 0 ≤ edgeProduct w H :=
    Finset.prod_nonneg fun _ _ => hw _ _
  have hp : PaperCover (G:=G) (edgeProduct w) := by
    intro ι _ H p J _ _ h
    exact (exact_product h w).le
  have hpen : PaperCover (fun H => edgeProduct w H * Real.exp (-F H)) := penalty hf hp hn
  intro ι _ H p J he hp' h
  exact cutoff hpen (fun K => mul_nonneg (hn K) (Real.exp_pos _).le) n H p J he hp' h
end
end Allocation
end CoulombR3.Section2




