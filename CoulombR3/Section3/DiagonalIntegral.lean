import CoulombR3.Section3.DiagonalStays
open MeasureTheory Set SimpleGraph CoulombR3.Section2
open scoped Classical ENNReal
namespace CoulombR3.Section3.Diagonal
noncomputable section
variable {V : Type} [Fintype V]
set_option maxHeartbeats 1200000

omit [Fintype V] in
lemma elapsed_gaps (D_e : Finset (Sym2 V)) (t : D_e → ℝ) (R : ℕ)
    {s T : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) (ht : ∀ e, t e ∈ Icc 0 s) :
    sortedKeptGapProd D_e t ≤ (max 1 T)^R * walkLn R D_e.card T := by
  set eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
  set vals : Fin D_e.card → ℝ := fun i => t (eFin i)
  set sv : Fin D_e.card → ℝ := vals ∘ Tuple.sort vals
  have hsv_mono : Monotone sv := Tuple.monotone_sort vals
  set d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
  set J : Finset (Fin (D_e.card - 1)) := shortestGapSet R (D_e.card - 1) d
  have hT0 : 0 ≤ T := hs0.trans hsT
  have hd_nn : ∀ p : Fin (D_e.card - 1), 0 ≤ d p := fun p =>
    sub_nonneg.mpr (hsv_mono (Nat.le_succ p.val))
  have hsv_bounds : ∀ i : Fin D_e.card, 0 ≤ sv i ∧ sv i ≤ T := fun i =>
    ⟨(ht _).1, (ht _).2.trans hsT⟩
  have hd_le_T : ∀ p : Fin (D_e.card - 1), d p ≤ T := fun p => by
    have h1 := (hsv_bounds ⟨p.val, by omega⟩).1
    have h2 := (hsv_bounds ⟨p.val + 1, by omega⟩).2
    dsimp only [d]; linarith
  have hrem_sum : ∑ p ∈ Finset.univ \ J, d p ≤ T := by
    calc ∑ p ∈ Finset.univ \ J, d p
        ≤ ∑ p : Fin (D_e.card - 1), d p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hd_nn p
      _ ≤ T := sum_gaps_ofFn_le sv hsv_mono hT0 (fun i => (hsv_bounds i).1) (fun i => (hsv_bounds i).2)
  have hrem : (∏ p ∈ Finset.univ \ J, d p) ≤ walkLn R D_e.card T :=
    prod_remaining_gaps_le_walkLn R D_e.card hT0 (Finset.univ \ J)
      (card_compl_shortestGapSet R D_e.card d) d (fun p _ => hd_nn p) hrem_sum
  -- Combine!
  change orderedGapProd (List.ofFn sv) ≤ _
  rw [orderedGapProd_ofFn_eq_prod sv hsv_mono]
  have hsplit : (∏ p : Fin (D_e.card - 1), d p) = (∏ p ∈ J, d p) * ∏ p ∈ Finset.univ \ J, d p := by
    rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
  rw [hsplit]
  have first : (∏ p ∈ J, d p) ≤ (max 1 T)^R := by
    calc
      _ ≤ ∏ _p ∈ J, max 1 T := Finset.prod_le_prod₀ (fun p _ => hd_nn p)
        (fun p _ => (hd_le_T p).trans (le_max_right _ _))
      _ ≤ _ := by
        rw [Finset.prod_const]
        apply pow_le_pow_right₀ (le_max_left _ _)
        exact (card_shortestGapSet R _ d).le.trans (min_le_left _ _)
  exact mul_le_mul first hrem (Finset.prod_nonneg fun p _ => hd_nn p) (by positivity)

theorem fixed_support (D : Finset (Sym2 V)) (R : ℕ)
    (E : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (A : (D → ℕ) → Prop)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (τ : Sym2 V → ℝ) {s T : ℝ} (hs : 0 ≤ s) (ht : s ≤ T)
    (finite : ∀ e ∈ D, edgeMoment k τ s e ≠ ⊤) :
    (∑' r : {r : D → ℕ // A r}, fixedRepWeightedSum D E k s r.val) ≤
    2 * (2 : ℝ≥0∞)^D.card *
      (∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * (edgeMoment k τ s e).toReal))) *
      ((∏ e : D, ∫⁻ u in Icc 0 s, k e.val u) *
        ENNReal.ofReal ((max 1 T)^R * walkLn R D.card T)) := by
  have b := weighted_insertions D E A k hk τ s (fun _ => 1) (by simp) finite
    (fun _ => True) (by simp) (by intros; trivial)
  simp only [one_pow,Finset.prod_const_one,one_mul,and_true] at b
  apply b.trans
  apply mul_le_mul' le_rfl
  let f := fun e : D => (Icc 0 s).indicator (k e.val)
  have p : (∏ e : D, ∫⁻ u in Icc 0 s, k e.val u) = ∫⁻ t : D → ℝ, ∏ e : D, f e (t e) := by
    rw [lintegral_pi_prod f (fun e => (hk _).indicator measurableSet_Icc)]
    exact Finset.prod_congr rfl fun e _ => (lintegral_indicator measurableSet_Icc _).symm
  rw [p,← lintegral_mul_const' _ _ (ENNReal.ofReal_ne_top : ENNReal.ofReal ((max 1 T)^R * walkLn R D.card T) ≠ ⊤)]
  have m : MeasurableSet {t : D → ℝ | ∀ e, t e ∈ Icc 0 s} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun e => (measurable_pi_apply e) measurableSet_Icc
  refine le_trans (setLIntegral_mono' m ?_) (lintegral_mono' Measure.restrict_le_self le_rfl)
  intro t h
  have ht' : ∀ e, t e ∈ Icc 0 s := h
  simp only [f,indicator_of_mem (ht' _)]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (elapsed_gaps D t R hs ht ht'))
end
end CoulombR3.Section3.Diagonal
