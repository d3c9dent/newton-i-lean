import NewtonI.Words.Fixed

/- Adapted from CoulombR3.Section3.WordsWalk. Newton uses two local
centres and one full first moment per edge. -/
open MeasureTheory Set SimpleGraph CoulombR3.Section3
open scoped Classical ENNReal
namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4200
variable {V : Type*} [DecidableEq V]

lemma term_algebra {ι : Type*} [Fintype ι]
    (D_card m₁ : ℕ) (RegI : Set ι) (r : ι → ℕ)
    (z_reg : ℝ≥0∞) (hz_ge1 : 1 ≤ z_reg) (hz_ne_top : z_reg ≠ ⊤)
    (hm₁ : m₁ ≤ ∑ e : ι, if e ∈ RegI then r e else 0)
    (m_val : ι → ℝ≥0∞) (I_kept : ℝ≥0∞) :
    (2 : ℝ≥0∞) ^ (D_card + (∑ e : ι, r e) + 1) *
      ((∏ e : ι, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞)) * I_kept) ≤
    2 * (2 : ℝ≥0∞) ^ D_card * (z_reg⁻¹) ^ m₁ * I_kept *
      ∏ e : ι, (4 * ((if e ∈ RegI then z_reg else 1) * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞) := by
  let z : ι → ℝ≥0∞ := fun e => if e ∈ RegI then z_reg else 1
  have hpow2 : (2 : ℝ≥0∞) ^ (D_card + (∑ e : ι, r e) + 1) =
      2 * (2 : ℝ≥0∞) ^ D_card * ∏ e : ι, (2 : ℝ≥0∞) ^ (r e) := by
    have h1 : D_card + (∑ e : ι, r e) + 1 = 1 + D_card + ∑ e : ι, r e := by omega
    rw [h1, pow_add, pow_add, pow_one, Finset.prod_pow_eq_pow_sum]
  have hz_gain : (1 : ℝ≥0∞) ≤ (z_reg⁻¹) ^ m₁ * ∏ e : ι, (z e) ^ (r e) := by
    have hprod_ge : z_reg ^ m₁ ≤ ∏ e : ι, (z e) ^ (r e) := by
      apply (pow_le_pow_right₀ hz_ge1 hm₁).trans_eq
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases h : e ∈ RegI <;> simp [z,h]
    have hinv : (z_reg⁻¹) ^ m₁ * z_reg ^ m₁ = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel (ne_of_gt (lt_of_lt_of_le zero_lt_one hz_ge1)) hz_ne_top, one_pow]
    calc (1 : ℝ≥0∞) = (z_reg⁻¹) ^ m₁ * z_reg ^ m₁ := hinv.symm
      _ ≤ (z_reg⁻¹) ^ m₁ * ∏ e : ι, (z e) ^ (r e) := mul_le_mul' le_rfl hprod_ge
  have hprod_comb :
      (∏ e : ι, (2 : ℝ≥0∞) ^ (r e)) * (∏ e : ι, (z e) ^ (r e)) *
        (∏ e : ι, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞)) =
      ∏ e : ι, (4 * (z e * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [div_eq_mul_inv]
    rw [← mul_assoc, ← mul_pow, ← mul_pow]
    congr 2
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4]
    ring
  rw [hpow2]
  have hrew1 : 2 * (2 : ℝ≥0∞) ^ D_card * (∏ e : ι, (2 : ℝ≥0∞) ^ (r e)) *
      ((∏ e : ι, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞)) * I_kept) =
      (2 * (2 : ℝ≥0∞) ^ D_card * I_kept * 1) *
      ((∏ e : ι, (2 : ℝ≥0∞) ^ (r e)) *
        (∏ e : ι, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞))) := by ring
  have hrew2 : 2 * (2 : ℝ≥0∞) ^ D_card * I_kept * ((z_reg⁻¹) ^ m₁ * ∏ e : ι, (z e) ^ (r e)) *
      ((∏ e : ι, (2 : ℝ≥0∞) ^ (r e)) *
        (∏ e : ι, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞))) =
      2 * (2 : ℝ≥0∞) ^ D_card * (z_reg⁻¹) ^ m₁ * I_kept *
      ((∏ e : ι, (2 : ℝ≥0∞) ^ (r e)) * (∏ e : ι, (z e) ^ (r e)) *
        (∏ e : ι, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞))) := by ring
  rw [hrew1]
  refine (mul_le_mul' (mul_le_mul' le_rfl hz_gain) le_rfl).trans ?_
  rw [hrew2, hprod_comb]


variable [Fintype V]

theorem summation
    (D : Finset (Sym2 V)) (Reg : Set (Sym2 V)) (m₁ : ℕ)
    (AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (AllowedR : (D → ℕ) → Prop)
    (hAllowedR_m1 : ∀ r, AllowedR r →
      m₁ ≤ ∑ e : D, if e.val ∈ Reg then r e else 0)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (C : Centers (Sym2 V)) (s : ℝ)
    (z_reg : ℝ≥0∞) (hz_ge1 : 1 ≤ z_reg) (hz_ne_top : z_reg ≠ ⊤)
    (hm_ne_top : ∀ e ∈ D, moment k C s e ≠ ⊤)
    (P : (D → ℝ) → Prop) (hP_meas : MeasurableSet {t : D → ℝ | P t})
    (hP_realized : ∀ (r : D → ℕ) (E : Fin (D.card + ∑ e : D, r e) → Sym2 V)
      (K : D → Fin (D.card + ∑ e : D, r e)),
      AllowedR r → AllowedE E → IsValidRepConfig D r (D.card + ∑ e : D, r e) E K →
      ∀ t ∈ strictOrderedSimplex s (D.card + ∑ e : D, r e), t ∈ nearRegion D C.τ E K → P (t ∘ K)) :
    (∑' r : {r : D → ℕ // AllowedR r},
      fixedRepWeightedSum D AllowedE k s r.val) ≤
      2 * (2 : ℝ≥0∞) ^ D.card *
        (∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * moment k C s e).toReal))) *
        (z_reg⁻¹) ^ m₁ *
        ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
          (∏ e : D, k e.val (t e)) * ENNReal.ofReal (adjustedGap D C t) := by
  let I_kept : ℝ≥0∞ :=
    ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
      (∏ e : D, k e.val (t e)) * ENNReal.ofReal (adjustedGap D C t)
  let RegD : Set D := {e : D | e.val ∈ Reg}
  let m_val : D → ℝ≥0∞ := fun e => moment k C s e.val
  have hz_top : ∀ e : D, (if e ∈ RegD then z_reg else 1) ≠ ⊤ := fun e => by
    split_ifs <;> [exact hz_ne_top; exact ENNReal.one_ne_top]
  let term : (D → ℕ) → ℝ≥0∞ := fun r =>
    2 * (2 : ℝ≥0∞) ^ D.card * (z_reg⁻¹) ^ m₁ * I_kept *
      ∏ e : D, (4 * ((if e ∈ RegD then z_reg else 1) * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞)
  -- Step 1: Bound each `r`-term via `fixed_repetitions` + `term_algebra`
  have hterm : ∀ r : {r : D → ℕ // AllowedR r},
      fixedRepWeightedSum D AllowedE k s r.val ≤ term r.val := by
    intro ⟨r, hr⟩
    unfold fixedRepWeightedSum
    dsimp only [term]
    have hfix := fixed_repetitions D AllowedE r (D.card + ∑ e : D, r e) k hk C s P hP_meas
      (fun E K hAE hvalid t ht hnear => hP_realized r E K hr hAE hvalid t ht hnear)
    have hm₁_D : m₁ ≤ ∑ e : D, if e ∈ RegD then r e else 0 := by
      simpa [RegD] using hAllowedR_m1 r hr
    have halg := term_algebra D.card m₁ RegD r z_reg hz_ge1 hz_ne_top
      hm₁_D m_val I_kept
    exact (mul_le_mul' le_rfl hfix).trans halg
  -- Step 2: Sum over all `r : D → ℕ` and apply `ennreal_tsum_pi_prod` + `ennreal_tsum_pow_div_factorial`
  have htsum_prod :
      (∑' r : D → ℕ,
        ∏ e : D, (4 * ((if e ∈ RegD then z_reg else 1) * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞)) =
      ∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * moment k C s e).toReal)) := by
    rw [ennreal_tsum_pi_prod (fun (e : D) (m : ℕ) =>
      (4 * ((if e ∈ RegD then z_reg else 1) * m_val e)) ^ m / (m.factorial : ℝ≥0∞))]
    refine Finset.prod_bij (fun (e : D) _ => e.val)
      (fun e _ => e.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩)
      (fun e _ => ?_)
    have hne_top : 4 * ((if e ∈ RegD then z_reg else 1) * m_val e) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (hz_top e) (hm_ne_top e.val e.2))
    rw [ennreal_tsum_pow_div_factorial hne_top, ENNReal.toReal_mul]
    simp [RegD, m_val]
  have h1 : (∑' r : {r : D → ℕ // AllowedR r}, fixedRepWeightedSum D AllowedE k s r.val) ≤
      ∑' r : {r : D → ℕ // AllowedR r}, term r.val := tsum_le_tsum hterm
  have h2 : (∑' r : {r : D → ℕ // AllowedR r}, term r.val) ≤ ∑' r : D → ℕ, term r :=
    tsum_comp_le_tsum_of_injective Subtype.val_injective term
  have h3 : (∑' r : D → ℕ, term r) =
      2 * (2 : ℝ≥0∞) ^ D.card *
        (∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * moment k C s e).toReal))) *
        (z_reg⁻¹) ^ m₁ * I_kept := by
    dsimp only [term]
    rw [ENNReal.tsum_mul_left, htsum_prod]
    set A : ℝ≥0∞ := 2 * (2 : ℝ≥0∞) ^ D.card
    set B : ℝ≥0∞ := (z_reg⁻¹) ^ m₁
    set Z : ℝ≥0∞ := ∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * moment k C s e).toReal))
    rw [mul_assoc (A * B) I_kept Z, mul_comm I_kept Z, ← mul_assoc (A * B) Z I_kept,
      mul_assoc A B Z, mul_comm B Z, ← mul_assoc A Z B]
  exact (h1.trans h2).trans_eq h3


end
end NewtonI.Words
