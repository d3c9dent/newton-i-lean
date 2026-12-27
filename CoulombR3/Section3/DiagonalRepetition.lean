import CoulombR3.Section3.DiagonalWords
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior

def twice (k : Kernel V) : Kernel V := fun e t => 2 * k e t

def fibre (D : Finset (Sym2 V)) (l : ℕ) :=
  Finset.univ.filter (fun W : Seq V l => used W = D)

def fibreWeight (D : Finset (Sym2 V)) (k : Kernel V) (s : ℝ) :=
  ∑' l : ℕ, ∑ W ∈ fibre D l, edgeWordWeight (twice k) s W

omit [Fintype V] in
lemma twice_word (k : Kernel V) (mk : ∀ e, Measurable (k e)) (s : ℝ)
    {l : ℕ} (W : Seq V l) :
    edgeWordWeight (twice k) s W = 2^l * edgeWordWeight k s W := by
  change (∫⁻ t in orderedSimplex s l, density (twice k) W t) =
    2^l * (∫⁻ t in orderedSimplex s l, density k W t)
  rw [← lintegral_const_mul _ (density_meas k mk W)]
  apply lintegral_congr
  intro t
  simp [density,twice,Finset.prod_mul_distrib,mul_assoc]

theorem repetition_bound (D_e : Finset (Sym2 V)) (k : Kernel V)
    (mk : ∀ e, Measurable (k e)) (s : ℝ) :
    fibreWeight D_e k s ≤
      ∑' r : {_r : D_e → ℕ // True}, fixedRepWeightedSum D_e (fun _ => True) k s r.val := by
  let AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop := fun _ => True
  let AllowedR : (D_e → ℕ) → Prop := fun _ => True
  let len : {r : D_e → ℕ // AllowedR r} → ℕ := fun r => D_e.card + ∑ e : D_e, r.val e
  have hfixed_l : ∀ l : ℕ,
      (∑ W ∈ fibre D_e l, edgeWordWeight (twice k) s W) ≤
      ∑' r : {r : {r : D_e → ℕ // AllowedR r} // len r = l},
        fixedRepWeightedSum D_e AllowedE k s r.val.val := by
    intro l
    let E_set := fibre D_e l
    have hgroup_E : (∑ W ∈ E_set, edgeWordWeight (twice k) s W) ≤
        (2 : ℝ≥0∞) ^ (l+1) * ∑ W ∈ E_set, edgeWordWeight k s W := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro W _
      rw [twice_word k mk]
      exact mul_le_mul' (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 2) (by omega)) le_rfl
    let repFun : (Fin l → Sym2 V) → (D_e → ℕ) := fun E e =>
      (Finset.univ.filter fun j : Fin l => E j = e.val).card - 1
    have hE_prop : ∀ E ∈ E_set,
        AllowedE E ∧ (∀ j, E j ∈ D_e) ∧
        (∀ e : D_e, (Finset.univ.filter fun j => E j = e.val).card = repFun E e + 1) ∧
        AllowedR (repFun E) ∧ D_e.card + ∑ e : D_e, repFun E e = l := by
      intro E hE
      have hsupp : used E = D_e := (Finset.mem_filter.mp hE).2
      have hmem (j : Fin l) : E j ∈ D_e := hsupp ▸ Finset.mem_image_of_mem E (Finset.mem_univ j)
      have hcnt_pos : ∀ e : D_e, 1 ≤ (Finset.univ.filter fun j : Fin l => E j = e.val).card := by
        intro e
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (show e.val ∈ used E from hsupp.symm ▸ e.2)
        exact Finset.card_pos.mpr ⟨j, by simp [hj]⟩
      have hcnt_eq : ∀ e : D_e, (Finset.univ.filter fun j : Fin l => E j = e.val).card = repFun E e + 1 :=
        fun e => (Nat.sub_add_cancel (hcnt_pos e)).symm
      have hsum_l : D_e.card + ∑ e : D_e, repFun E e = l := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin l => (⟨E j, hmem j⟩ : D_e))
          (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        have h1 : l = ∑ e : D_e, (Finset.univ.filter fun j : Fin l => E j = e.val).card := by
          simpa [Subtype.ext_iff] using hfib
        apply Eq.trans _ h1.symm
        have h2 : ∑ e : D_e, (Finset.univ.filter fun j : Fin l => E j = e.val).card =
            ∑ e : D_e, (repFun E e + 1) := Finset.sum_congr rfl fun e _ => hcnt_eq e
        rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one, add_comm]
      exact ⟨trivial,hmem,hcnt_eq,trivial,hsum_l⟩
    let R_l : Finset (D_e → ℕ) := E_set.image repFun
    have hsplit_R : (2 : ℝ≥0∞) ^ (l + 1) * ∑ E ∈ E_set, edgeWordWeight k s E ≤
        ∑ r ∈ R_l, (2 : ℝ≥0∞) ^ (l + 1) * fixedRepEdgeSum D_e AllowedE k s r l := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := repFun) (t := R_l)
        (fun E hE => Finset.mem_image_of_mem repFun hE), Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => mul_le_mul' le_rfl ?_
      unfold fixedRepEdgeSum
      refine Finset.sum_le_sum_of_subset fun E hE => ?_
      rcases Finset.mem_filter.mp hE with ⟨hE_in, rfl⟩
      have hp := hE_prop E hE_in
      simp only [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hp.1, hp.2.1, hp.2.2.1⟩

    let embedR : R_l → {r : {r : D_e → ℕ // AllowedR r} // len r = l} := fun r =>
      let hE := Finset.mem_image.mp r.2
      ⟨⟨r.val, by rcases hE with ⟨E, hE_in, eq⟩; rw [← eq]; exact (hE_prop E hE_in).2.2.2.1⟩,
        by rcases hE with ⟨E, hE_in, eq⟩; change D_e.card + ∑ e : D_e, r.val e = l; rw [← eq]; exact (hE_prop E hE_in).2.2.2.2⟩
    have hembed_inj : Function.Injective embedR := fun a b hEq =>
      Subtype.ext (congrArg (fun x => x.val.val) hEq)
    have hfin_le_tsum : (∑ r ∈ R_l, (2 : ℝ≥0∞) ^ (l + 1) * fixedRepEdgeSum D_e AllowedE k s r l) ≤
        ∑' r : {r : {r : D_e → ℕ // AllowedR r} // len r = l},
          fixedRepWeightedSum D_e AllowedE k s r.val.val := by
      rw [← Finset.sum_coe_sort R_l (fun r => (2 : ℝ≥0∞) ^ (l + 1) * fixedRepEdgeSum D_e AllowedE k s r l),
        ← tsum_fintype (L := .unconditional _)]
      have hcongr : (fun r : R_l => (2 : ℝ≥0∞) ^ (l + 1) * fixedRepEdgeSum D_e AllowedE k s r.val l) =
          fun r : R_l => fixedRepWeightedSum D_e AllowedE k s (embedR r).val.val := by
        funext r
        unfold fixedRepWeightedSum
        have hlen : D_e.card + ∑ e : D_e, (embedR r).val.val e = l := (embedR r).2
        rw [hlen]
  
      rw [hcongr]
      exact tsum_comp_le_tsum_of_injective hembed_inj
        (fun r : {r : {r : D_e → ℕ // AllowedR r} // len r = l} =>
          fixedRepWeightedSum D_e AllowedE k s r.val.val)
    exact hgroup_E.trans (hsplit_R.trans hfin_le_tsum)
  have hsum_l := tsum_le_tsum hfixed_l
  let eSig : (Σ l : ℕ, {r : {r : D_e → ℕ // AllowedR r} // len r = l}) ≃ {r : D_e → ℕ // AllowedR r} :=
    { toFun := fun p => p.2.val
      invFun := fun r => ⟨len r, ⟨r, rfl⟩⟩
      left_inv := fun ⟨l, ⟨r, hl⟩⟩ => by subst hl; rfl
      right_inv := fun _ => rfl }
  have hreindex :
      (∑' l : ℕ, ∑' r : {r : {r : D_e → ℕ // AllowedR r} // len r = l},
        fixedRepWeightedSum D_e AllowedE k s r.val.val) =
      ∑' r : {r : D_e → ℕ // AllowedR r}, fixedRepWeightedSum D_e AllowedE k s r.val := by
    rw [← tsum_sigma]
    exact Equiv.tsum_eq eSig (fun r => fixedRepWeightedSum D_e AllowedE k s r.val)
  exact hsum_l.trans_eq hreindex

def invoiceAt (stop : Finset (Sym2 V) → Prop) (k : Kernel V) (B Y : ℝ≥0∞)
    (s : ℝ) (D : Finset (Sym2 V)) (l : ℕ) :=
  (∑ W ∈ fibre D l, edgeWordWeight (twice k) s W) * price stop B Y D

lemma row_ok (good : Finset (Sym2 V) → Prop) {l : ℕ} {W : Seq V (l+1)}
    (h : W ∈ row good l) : good (used W) := (Finset.mem_filter.mp h).2

theorem by_support (S : Finset (Finset (Sym2 V))) (stop : Finset (Sym2 V) → Prop)
    (k : Kernel V) (B Y : ℝ≥0∞) (s : ℝ) :
    totalWords (· ∈ S) stop (twice k) B Y s ≤
      ∑ D ∈ S, fibreWeight D k s * price stop B Y D := by
  let a := fun l => ∑ D ∈ S, invoiceAt stop k B Y s D l
  apply le_trans (b:=∑' n, a (n+1))
  · apply tsum_le_tsum
    intro l
    dsimp only [a]
    rw [← Finset.sum_fiberwise_of_maps_to (s:=row (· ∈ S) l) (g:=used) (t:=S) (fun W hw => row_ok _ hw)]
    apply Finset.sum_le_sum
    intro D _
    unfold invoiceAt
    rw [Finset.sum_mul]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (show ((row (· ∈ S) l).filter (fun W => used W = D)) ⊆ fibre D (l+1) from
        fun W h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
      (fun _ _ _ => bot_le))
    apply Finset.sum_le_sum
    intro W hw
    unfold terminal
    rw [(Finset.mem_filter.mp hw).2]
  have h : (∑' n, a (n+1)) ≤ ∑' n, a n := by
    rw [tsum_eq_zero_add' (f:=a) CompleteLattice.summable]
    exact le_add_self
  apply h.trans
  unfold a
  rw [Summable.tsum_finsetSum (f:=invoiceAt stop k B Y s) (fun _ _ => CompleteLattice.summable)]
  apply Finset.sum_le_sum
  intro D _
  unfold invoiceAt fibreWeight
  rw [ENNReal.tsum_mul_right]

theorem fibre_physical {s Cm L : ℝ}
    (u : Sym2 V → Slot s) (k : Kernel V) (mk : ∀ e, Measurable (k e))
    (S T : ℝ) (R : ℕ) (D : Finset (Sym2 V)) (w : Sym2 V → ℝ)
    (hb : ∀ (E : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop) (A : (D → ℕ) → Prop),
      SeriesBound u k S T R D w Cm L E A) :
    fibreWeight D (fun e => (u e).pull (k e)) S ≤
      2 * 2^D.card * (ENNReal.ofReal (Real.exp (4*Cm)))^D.card *
      (((ENNReal.ofReal L)^D.card * ∏ e ∈ D, ENNReal.ofReal (w e)) *
        ENNReal.ofReal ((max 1 T)^R * walkLn R D.card T)) := by
  have mp (e) := ((u e).bound _ (mk e) 0 S).1
  exact (repetition_bound D _ mp S).trans (hb (fun _ => True) (fun _ => True))

end
end CoulombR3.Section3.Diagonal
