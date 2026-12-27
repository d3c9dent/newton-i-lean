import NewtonI.Words.Centers

/- Adapted from CoulombR3.Section3.WordsWalk. Newton uses two local
centres and one full first moment per edge. -/
open MeasureTheory Set SimpleGraph CoulombR3.Section3
open scoped Classical ENNReal
namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4200
variable {V : Type*} [DecidableEq V]

def moment (k : Sym2 V → ℝ → ℝ≥0∞) (C : Centers (Sym2 V)) (s : ℝ) (e : Sym2 V) :=
  ∫⁻ t in Icc 0 s, ENNReal.ofReal (C.d e t) * k e t

lemma extra_integral
    (D : Finset (Sym2 V)) (r : D → ℕ)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (C : Centers (Sym2 V)) (s : ℝ) (sD : Finset D) :
    (∫⁻ u : (Σ e : sD, Fin (r e.val)) → ℝ,
      ∏ e : sD, (strictOrderedSimplex s (r e.val)).indicator
        (fun w : Fin (r e.val) → ℝ =>
          ∏ a : Fin (r e.val), (ENNReal.ofReal (2 * (C.d e.val.val (w a))) * k e.val.val (w a)))
        (fun a => u ⟨e, a⟩)) =
    ∏ e ∈ sD, (2 * moment k C s e) ^ (r e) / ((r e).factorial : ℝ≥0∞) := by
  induction sD using Finset.induction_on with
  | empty =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, MeasureTheory.lintegral_const, one_mul]
    change (Measure.pi fun _ : (Σ e : (∅ : Finset D), Fin (r e.val)) => (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]
    have : IsEmpty (Σ e : (∅ : Finset D), Fin (r e.val)) := ⟨fun ⟨⟨_, h⟩, _⟩ => Finset.notMem_empty _ h⟩
    simp
  | @insert e₀ tD he₀ ih =>
    let eSplit : (Σ e : ↥(insert e₀ tD), Fin (r e.val)) ≃
        Fin (r e₀) ⊕ (Σ e : tD, Fin (r e.val)) :=
      { toFun := fun ⟨⟨e, he⟩, a⟩ =>
          if h : e = e₀ then Sum.inl (h ▸ a)
          else Sum.inr ⟨⟨e, (Finset.mem_insert.mp he).resolve_left h⟩, a⟩
        invFun := fun
          | Sum.inl a => ⟨⟨e₀, Finset.mem_insert_self e₀ tD⟩, a⟩
          | Sum.inr ⟨⟨e, he⟩, a⟩ => ⟨⟨e, Finset.mem_insert_of_mem he⟩, a⟩
        left_inv := fun ⟨⟨e, he⟩, a⟩ => by
          by_cases h : e = e₀
          · subst h; simp
          · simp [h]
        right_inv := fun x => by
          cases x with
          | inl a => simp
          | inr p =>
            rcases p with ⟨⟨e, he⟩, a⟩
            have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
            simp [hne] }
    have hmp1 := MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin (r e₀) ⊕ (Σ e : tD, Fin (r e.val)) => ℝ) eSplit
    have hmp2 := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
      (fun _ : Fin (r e₀) ⊕ (Σ e : tD, Fin (r e.val)) => ℝ)
    let eTot := (MeasurableEquiv.piCongrLeft (fun _ : Fin (r e₀) ⊕ (Σ e : tD, Fin (r e.val)) => ℝ) eSplit).trans
      (MeasurableEquiv.sumPiEquivProdPi _)
    have hmp : MeasurePreserving eTot volume volume := hmp2.comp hmp1
    let g₀ : (Fin (r e₀) → ℝ) → ℝ≥0∞ :=
      (strictOrderedSimplex s (r e₀)).indicator fun w =>
        ∏ a : Fin (r e₀), (ENNReal.ofReal (2 * (C.d e₀.val (w a))) * k e₀.val (w a))
    let gRest : ((Σ e : tD, Fin (r e.val)) → ℝ) → ℝ≥0∞ := fun u =>
      ∏ e : tD, (strictOrderedSimplex s (r e.val)).indicator
        (fun w : Fin (r e.val) → ℝ =>
          ∏ a : Fin (r e.val), (ENNReal.ofReal (2 * (C.d e.val.val (w a))) * k e.val.val (w a)))
        (fun a => u ⟨e, a⟩)
    have hg₀_meas : Measurable g₀ :=
      (Finset.measurable_prod _ fun a _ =>
        (ENNReal.measurable_ofReal.comp
          (measurable_const.mul ((C.cd e₀.val).measurable.comp (measurable_pi_apply a)))).mul
        ((hk e₀.val).comp (measurable_pi_apply a))).indicator (strictOrderedSimplex_measurableSet s (r e₀))
    have hgRest_meas : Measurable gRest :=
      Finset.measurable_prod _ fun e _ =>
        ((Finset.measurable_prod _ fun a _ =>
          (ENNReal.measurable_ofReal.comp
            (measurable_const.mul ((C.cd e.val.val).measurable.comp (measurable_pi_apply a)))).mul
          ((hk e.val.val).comp (measurable_pi_apply a))).indicator
          (strictOrderedSimplex_measurableSet s (r e.val))).comp
        (measurable_pi_iff.mpr fun a => measurable_pi_apply (⟨e, a⟩ : Σ e : tD, Fin (r e.val)))
    have heTot_inl : ∀ (u : (Σ e : ↥(insert e₀ tD), Fin (r e.val)) → ℝ) (a : Fin (r e₀)),
        (eTot u).1 a = u ⟨⟨e₀, Finset.mem_insert_self e₀ tD⟩, a⟩ := by
      intro u a
      change Equiv.piCongrLeft (fun _ : Fin (r e₀) ⊕ (Σ e : tD, Fin (r e.val)) => ℝ) eSplit u (Sum.inl a) = _
      have h1 : Sum.inl a = eSplit ⟨⟨e₀, Finset.mem_insert_self e₀ tD⟩, a⟩ := by simp [eSplit]
      rw [h1]
      simp
    have heTot_inr : ∀ (u : (Σ e : ↥(insert e₀ tD), Fin (r e.val)) → ℝ) (e : tD) (a : Fin (r e.val)),
        (eTot u).2 ⟨e, a⟩ = u ⟨⟨e.val, Finset.mem_insert_of_mem e.2⟩, a⟩ := by
      intro u e a
      change Equiv.piCongrLeft (fun _ : Fin (r e₀) ⊕ (Σ e : tD, Fin (r e.val)) => ℝ) eSplit u (Sum.inr ⟨e, a⟩) = _
      have hne : e.val ≠ e₀ := fun h => he₀ (h ▸ e.2)
      have h1 : Sum.inr ⟨e, a⟩ = eSplit ⟨⟨e.val, Finset.mem_insert_of_mem e.2⟩, a⟩ := by simp [eSplit, hne]
      rw [h1]
      simp
    have hrew : (fun u : (Σ e : ↥(insert e₀ tD), Fin (r e.val)) → ℝ =>
        ∏ e : ↥(insert e₀ tD), (strictOrderedSimplex s (r e.val)).indicator
          (fun w : Fin (r e.val) → ℝ =>
            ∏ a : Fin (r e.val), (ENNReal.ofReal (2 * (C.d e.val.val (w a))) * k e.val.val (w a)))
          (fun a => u ⟨e, a⟩)) =
        fun u => g₀ (eTot u).1 * gRest (eTot u).2 := by
      ext u
      have hprod_ins : (∏ e : ↥(insert e₀ tD), (strictOrderedSimplex s (r e.val)).indicator
          (fun w : Fin (r e.val) → ℝ =>
            ∏ a : Fin (r e.val), (ENNReal.ofReal (2 * (C.d e.val.val (w a))) * k e.val.val (w a)))
          (fun a => u ⟨e, a⟩)) =
        (strictOrderedSimplex s (r e₀)).indicator
          (fun w : Fin (r e₀) → ℝ =>
            ∏ a : Fin (r e₀), (ENNReal.ofReal (2 * (C.d e₀.val (w a))) * k e₀.val (w a)))
          (fun a => u ⟨⟨e₀, Finset.mem_insert_self e₀ tD⟩, a⟩) *
        (∏ e : tD, (strictOrderedSimplex s (r e.val)).indicator
          (fun w : Fin (r e.val) → ℝ =>
            ∏ a : Fin (r e.val), (ENNReal.ofReal (2 * (C.d e.val.val (w a))) * k e.val.val (w a)))
          (fun a => u ⟨⟨e.val, Finset.mem_insert_of_mem e.2⟩, a⟩)) := by
        let eIns : ↥(insert e₀ tD) ≃ Unit ⊕ ↥tD :=
          { toFun := fun ⟨e, he⟩ =>
              if h : e = e₀ then Sum.inl ()
              else Sum.inr ⟨e, (Finset.mem_insert.mp he).resolve_left h⟩
            invFun := fun
              | Sum.inl () => ⟨e₀, Finset.mem_insert_self e₀ tD⟩
              | Sum.inr ⟨e, he⟩ => ⟨e, Finset.mem_insert_of_mem he⟩
            left_inv := fun ⟨e, he⟩ => by by_cases h : e = e₀ <;> simp [h]
            right_inv := fun
              | Sum.inl () => by simp
              | Sum.inr ⟨e, he⟩ => by have hne : e ≠ e₀ := fun h => he₀ (h ▸ he); simp [hne] }
        rw [← eIns.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique]
        rfl
      rw [hprod_ins]
      congr 1
      · congr 1; funext a; exact (heTot_inl u a).symm
      · refine Finset.prod_congr rfl fun e _ => ?_
        congr 1; funext a; exact (heTot_inr u e a).symm
    rw [hrew, hmp.lintegral_comp_emb eTot.measurableEmbedding (fun p => g₀ p.1 * gRest p.2),
      Measure.volume_eq_prod, MeasureTheory.lintegral_prod_mul hg₀_meas.aemeasurable hgRest_meas.aemeasurable,
      ih, Finset.prod_insert he₀]
    congr 1
    rw [MeasureTheory.lintegral_indicator (strictOrderedSimplex_measurableSet s (r e₀))]
    let f₀ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (2 * (C.d e₀.val (t))) * k e₀.val t
    have hf₀_meas : Measurable f₀ :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (C.cd e₀.val).measurable)).mul (hk e₀.val)
    have hae0 : (orderedSimplex s (r e₀) : Set (Fin (r e₀) → ℝ)) =ᵐ[volume]
        strictOrderedSimplex s (r e₀) := by
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null (t := {w : Fin (r e₀) → ℝ | ¬ Function.Injective w}) ?_
          volume_not_injective_eq_zero
        intro w ⟨⟨hIcc, hmono⟩, hnot⟩ hinj
        exact hnot ⟨hIcc, fun a b hab =>
          lt_of_le_of_ne (hmono (le_of_lt hab)) (fun h => ne_of_lt hab (hinj h))⟩
      · have : strictOrderedSimplex s (r e₀) \ orderedSimplex s (r e₀) = ∅ := by
          ext w
          simp only [Set.mem_sdiff, strictOrderedSimplex, orderedSimplex, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          exact fun ⟨h1, h2⟩ h => h h1 h2.monotone
        rw [this, measure_empty]
    rw [← MeasureTheory.setLIntegral_congr hae0]
    have hfac := lintegral_orderedSimplex_prod f₀ hf₀_meas s (r e₀)
    have hmom : (∫⁻ t in Set.Icc 0 s, f₀ t) = 2 * moment k C s e₀ := by
      unfold f₀ moment
      have h2 : ∀ t, ENNReal.ofReal (2 * (C.d e₀.val (t))) * k e₀.val t =
          2 * (ENNReal.ofReal (C.d e₀.val (t)) * k e₀.val t) := by
        intro t
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc]
      simp_rw [h2]
      have hm0 : Measurable (fun t : ℝ => ENNReal.ofReal (C.d e₀.val (t)) * k e₀.val t) :=
        (ENNReal.measurable_ofReal.comp (C.cd e₀.val).measurable).mul (hk e₀.val)
      exact MeasureTheory.lintegral_const_mul 2 hm0
    rw [hmom] at hfac
    have hfac_ne0 : ((r e₀).factorial : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (r e₀)).ne'
    have hfac_ne_top : ((r e₀).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← hfac, div_eq_mul_inv, mul_comm ((r e₀).factorial : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hfac_ne0 hfac_ne_top, mul_one]

end
end NewtonI.Words
