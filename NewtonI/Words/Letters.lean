import NewtonI.Words.Realize
import NewtonI.Words.Summation

/- Adapted from CoulombR3.Section3.WordsIntegral, now grouping by
real edge sequences and counting regular repetitions with multiplicity. -/
open MeasureTheory Set SimpleGraph CoulombR3.Section3
open scoped Classical ENNReal
namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
variable {V : Type*} [Fintype V] [DecidableEq V]

def excess (D : Finset (Sym2 V)) {l : ℕ} (E : Fin l → Sym2 V) (e : D) :=
  (Finset.univ.filter fun j => E j = e.val).card - 1

def letters (D : Finset (Sym2 V)) (AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (AllowedR : (D → ℕ) → Prop) (l : ℕ) :=
  Finset.univ.filter fun E : Fin l → Sym2 V =>
    AllowedE E ∧ (∀ j, E j ∈ D) ∧ (∀ e : D, ∃ j, E j = e.val) ∧ AllowedR (excess D E)

def series (D : Finset (Sym2 V)) (AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (AllowedR : (D → ℕ) → Prop) (k : Sym2 V → ℝ → ℝ≥0∞) (s : ℝ) :=
  ∑' l : ℕ, (2 : ℝ≥0∞)^(l+1) * ∑ E ∈ letters D AllowedE AllowedR l, edgeWordWeight k s E

theorem series_le (D_e : Finset (Sym2 V)) (AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (AllowedR : (D_e → ℕ) → Prop) (k : Sym2 V → ℝ → ℝ≥0∞) (s : ℝ) :
    series D_e AllowedE AllowedR k s ≤
      ∑' r : {r : D_e → ℕ // AllowedR r}, fixedRepWeightedSum D_e AllowedE k s r.val := by
  let len : {r : D_e → ℕ // AllowedR r} → ℕ := fun r => D_e.card + ∑ e : D_e, r.val e
  have hfixed_l : ∀ l : ℕ,
      (2 : ℝ≥0∞)^(l+1) * ∑ E ∈ letters D_e AllowedE AllowedR l, edgeWordWeight k s E ≤
        ∑' r : {r : {r : D_e → ℕ // AllowedR r} // len r = l},
          fixedRepWeightedSum D_e AllowedE k s r.val.val := by
    intro l
    let E_set := letters D_e AllowedE AllowedR l
    let repFun := excess D_e (l:=l)
    have hE_prop : ∀ E ∈ E_set, AllowedE E ∧ (∀ j, E j ∈ D_e) ∧
        (∀ e : D_e, (Finset.univ.filter fun j => E j = e.val).card = repFun E e + 1) ∧
        AllowedR (repFun E) ∧ D_e.card + ∑ e : D_e, repFun E e = l := by
      intro E hE
      obtain ⟨ha,hmem,hpos,hr⟩ := (Finset.mem_filter.mp hE).2
      have hcnt_eq : ∀ e : D_e, (Finset.univ.filter fun j : Fin l => E j = e.val).card = repFun E e + 1 := by
        intro e
        have hh : 0 < (Finset.univ.filter fun j => E j = e.val).card := by
          obtain ⟨j,hj⟩ := hpos e
          exact Finset.card_pos.mpr ⟨j,by simp [hj]⟩
        exact (Nat.sub_add_cancel hh).symm
      refine ⟨ha,hmem,hcnt_eq,hr,?_⟩
      have hf := Finset.sum_card_fiberwise_eq_card_filter Finset.univ D_e E
      have he : (Finset.univ.filter fun j => E j ∈ D_e) = Finset.univ :=
        Finset.filter_true_of_mem (fun _ _ => hmem _)
      rw [he, Finset.card_univ, Fintype.card_fin, ← Finset.sum_coe_sort] at hf
      simp_rw [hcnt_eq] at hf
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        smul_eq_mul, mul_one, add_comm] at hf
      exact hf
    -- Group `E_set` fiberwise over `r ∈ R_l := E_set.image repFun`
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
    -- Map `R_l` injectively into `{r : {r : D_e → ℕ // AllowedR r} // len r = l}`!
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
    exact hsplit_R.trans hfin_le_tsum
  -- Step 2: Sum `hfixed_l` over `l : ℕ` and reindex `Σ l, {r // len r = l} ≃ {r // AllowedR r}`!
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

end
end NewtonI.Words
