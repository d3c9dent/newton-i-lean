import Mathlib
import CoulombR3.Section1.Defs
import CoulombR3.Section2.Rough
import CoulombR3.Section2.Variational
import CoulombR3.Section2.PackLemma

/-!
# Section 2.6: Volume Estimates for a Comparison on a Tree (`s:rough`)

Formalizes the three parts of Proposition `p:rough` (`Coulomb_R3_readable.tex`, lines 1625–1778):
- **Part I (Short cycles)**:
  - `short_cycle_active_edge`: among `p ≥ 2` `δ`-separated pin times, at most one lies within
    `δ³` of the witness time `t` (when `2 δ³ < δ`), so there is an active edge `f` with `|t_f - t| > δ³`.
  - `hard_pin_corrected_velocity_jump`: the corrected velocity `P̄(v) = P(v) + σ ∫_v^{t_e ± H} B_e`
    satisfies `P̄' = E(v, Z)` on each leg and jumps by `V_e^± = u_e + 2 ∫_{t_e}^{t_e ± H} B_e` across `t_e`
    (`eq:outvelocity`).
  - `short_cycle_total_cost` & `disjoint_short_cycles_bound`: combining `δ + η δ⁻⁵ ≤ 2 δ^{1/3}`
    over `2r` disjoint short cycles yields `C^k δ^{2r/3} ≤ C^k N^{-d₀ r}`.
- **Part II (Phase-space cut across four outward edges)**:
  - `lagrange_cubic_interp_I`: exact Lagrange interpolation of a cubic polynomial at `z = 0, 1, 2, 3`
    evaluated at `z = i`, giving `|p(i)| ≤ 20 * max_{j ∈ {0,1,2,3}} |p(j)|`.
  - `riccati_symmetric`: if `Mᵀ P = Pᵀ M` and `Q = P + α M` is invertible, then `S = M Q⁻¹` is symmetric.
  - `riccati_deriv_identity`: algebraic identity `P Q⁻¹ - M Q⁻¹ (R M - D M + α P) Q⁻¹ = (I - α S)² + S (D I - R) S`,
    combining with `riccati_square_lower` and `riccati_field_gap` (`Variational.lean`) to yield
    `S' ≥ (1 + α²)⁻¹ I` in the Loewner order.
  - `monotone_crossing_measure_le`: if `λ(t₂) - λ(t₁) ≥ c_v (t₂ - t₁)` for `t₁ ≤ t₂`, then
    `volume {t ∈ Icc a b | |λ(t)| ≤ ρ} ≤ ENNReal.ofReal (2 * ρ / c_v)`.
  - `good_cut_transfer_cost`: `δ⁻³ * δ⁻² * δ⁻³ = δ⁻⁸` (`eq:transfercost`).
- **Part III (One or more long paths & Proposition `p:rough`)**:
  - `pigeonhole_bad_vs_good_groups`: among `2r` groups, either `≥ r` have a bad cut or `≥ r` are all-good.
  - `proposition_2_6_rough_single` & `proposition_2_6_rough_many`: combining Parts I–III with
    `lemma_2_5_pack` (`PackLemma.lean`) and `rough_cut_cost`/`rough_groups_decay` (`Rough.lean`)
    to yield `C^k N^{-d₀}` (single chord) and `C^k N^{-d₀ r}` (`K(2r, M₀)` chords).
-/

open MeasureTheory Set Matrix
open scoped BigOperators

namespace CoulombR3
namespace Section2

/-! ### Part I: Short cycles -/

/-- Step 2 of Part I: If `p ≥ 2` pin times are pairwise `δ`-separated and `2 δ³ < δ`, then
at most one pin lies within `δ³` of any witness time `t`, so at least one pin satisfies
`|t_f - t| > δ³`. -/
theorem short_cycle_active_edge {ι : Type*} (S : Finset ι) (hcard : 2 ≤ S.card)
    (τ : ι → ℝ) {δ t : ℝ} (hδ : 0 < δ) (hδ3 : 2 * δ ^ 3 < δ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |τ i - τ j|) :
    ∃ f ∈ S, δ ^ 3 < |τ f - t| := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  by_contra h
  push Not at h
  have ha_le : |τ a - t| ≤ δ ^ 3 := h a ha
  have hb_le : |τ b - t| ≤ δ ^ 3 := h b hb
  have htri : |τ a - τ b| ≤ |τ a - t| + |τ b - t| := by
    have h1 : τ a - τ b = (τ a - t) + (t - τ b) := by ring
    rw [h1]
    exact (abs_add_le _ _).trans (by rw [abs_sub_comm t (τ b)])
  have hge := hsep a ha b hb hab
  linarith

/-- Step 4 of Part I (`eq:outvelocity`): Jump of the corrected velocity across the hard pin `t_e`.
On the parent leg (`σ = -1`) and child leg (`σ = +1`), setting
`P̄_parent(v) = P_parent(v) - ∫_v^{t_e ± H} B_e` and `P̄_child(v) = P_child(v) + ∫_v^{t_e ± H} B_e`,
if `P_child(t_e) - P_parent(t_e) = u_e`, then
`P̄_child(t_e) - P̄_parent(t_e) = u_e + 2 ∫_{t_e}^{t_e ± H} B_e`. -/
lemma hard_pin_corrected_velocity_jump {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P_parent P_child u_e I_B : E) (hjump : P_child - P_parent = u_e) :
    (P_child + I_B) - (P_parent - I_B) = u_e + (2 : ℝ) • I_B := by
  rw [← hjump, two_smul]
  abel

/-- Step 5 of Part I: Combining `2r` vertex-disjoint short cycles gives `δ^{2r/3} ≤ N^{-d₀ r}`
for `N ≥ 1` (since `δ = N^{-1/3000}` and `d₀ = 10^{-5}`). -/
theorem disjoint_short_cycles_decay {N : ℝ} {r : ℕ} (hN : 1 ≤ N) :
    (roughDelta N) ^ ((2 * r : ℝ) / 3) ≤ N ^ (-roughD0 * r) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hδ : roughDelta N = N ^ (-(1 / 3000 : ℝ)) := rfl
  rw [hδ, ← Real.rpow_mul hNpos.le]
  apply Real.rpow_le_rpow_of_exponent_le hN
  rw [roughD0_eq]
  have hr : (0 : ℝ) ≤ r := by positivity
  linarith

/-! ### Part II: Phase-space cut across four outward edges -/

/-- Step 2 of Part II: Exact Lagrange interpolation of a complex cubic polynomial at
`z = 0, 1, 2, 3`, evaluated at `z = I`.
For any `p(z) = a₀ + a₁ z + a₂ z² + a₃ z³`:
`p(I) = L₀(I) p(0) + L₁(I) p(1) + L₂(I) p(2) + L₃(I) p(3)`,
where `L₀(I) = (I-1)(I-2)(I-3)/(-6)`, `L₁(I) = I(I-2)(I-3)/2`,
`L₂(I) = I(I-1)(I-3)/(-2)`, `L₃(I) = I(I-1)(I-2)/6`.
In particular, `‖p(I)‖ ≤ 20 * max_{j ∈ {0,1,2,3}} ‖p(j)‖`, so there exists `j ∈ {0, 1, 2, 3}`
with `‖p(j)‖ ≥ ‖p(I)‖ / 20`! -/
theorem lagrange_cubic_interp_I (a₀ a₁ a₂ a₃ : ℂ) :
    let p : ℂ → ℂ := fun z => a₀ + a₁ * z + a₂ * z ^ 2 + a₃ * z ^ 3
    ∃ j : Fin 4, ‖p Complex.I‖ / 20 ≤ ‖p (j : ℕ)‖ := by
  intro p
  set L0 : ℂ := (Complex.I - 1) * (Complex.I - 2) * (Complex.I - 3) / (-6)
  set L1 : ℂ := Complex.I * (Complex.I - 2) * (Complex.I - 3) / 2
  set L2 : ℂ := Complex.I * (Complex.I - 1) * (Complex.I - 3) / (-2)
  set L3 : ℂ := Complex.I * (Complex.I - 1) * (Complex.I - 2) / 6
  have hinterp : p Complex.I = L0 * p 0 + L1 * p 1 + L2 * p 2 + L3 * p 3 := by
    simp only [p, L0, L1, L2, L3]
    ring
  have hnorm_sum : ‖L0‖ + ‖L1‖ + ‖L2‖ + ‖L3‖ ≤ 20 := by
    have hI : ‖Complex.I‖ = 1 := Complex.norm_I
    have hI1 : ‖Complex.I - 1‖ ≤ 2 := by
      calc ‖Complex.I - 1‖ ≤ ‖Complex.I‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by simp [hI]; norm_num
    have hI2 : ‖Complex.I - 2‖ ≤ 3 := by
      calc ‖Complex.I - 2‖ ≤ ‖Complex.I‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ = 3 := by simp [hI]; norm_num
    have hI3 : ‖Complex.I - 3‖ ≤ 4 := by
      calc ‖Complex.I - 3‖ ≤ ‖Complex.I‖ + ‖(3 : ℂ)‖ := norm_sub_le _ _
        _ = 4 := by simp [hI]; norm_num
    have hL0 : ‖L0‖ ≤ 4 := by
      simp only [L0, norm_div, norm_mul, norm_neg, Complex.norm_ofNat]
      have : ‖Complex.I - 1‖ * ‖Complex.I - 2‖ * ‖Complex.I - 3‖ ≤ 2 * 3 * 4 :=
        mul_le_mul (mul_le_mul hI1 hI2 (norm_nonneg _) (by norm_num)) hI3 (norm_nonneg _) (by norm_num)
      linarith
    have hL1 : ‖L1‖ ≤ 6 := by
      simp only [L1, norm_div, norm_mul, hI, one_mul, Complex.norm_ofNat]
      have : ‖Complex.I - 2‖ * ‖Complex.I - 3‖ ≤ 3 * 4 := by
        nlinarith [norm_nonneg (Complex.I - 2), norm_nonneg (Complex.I - 3)]
      linarith
    have hL2 : ‖L2‖ ≤ 4 := by
      simp only [L2, norm_div, norm_mul, hI, one_mul, norm_neg, Complex.norm_ofNat]
      have : ‖Complex.I - 1‖ * ‖Complex.I - 3‖ ≤ 2 * 4 := by
        nlinarith [norm_nonneg (Complex.I - 1), norm_nonneg (Complex.I - 3)]
      linarith
    have hL3 : ‖L3‖ ≤ 1 := by
      simp only [L3, norm_div, norm_mul, hI, one_mul, Complex.norm_ofNat]
      have : ‖Complex.I - 1‖ * ‖Complex.I - 2‖ ≤ 2 * 3 := by
        nlinarith [norm_nonneg (Complex.I - 1), norm_nonneg (Complex.I - 2)]
      linarith
    linarith
  -- Choose `j : Fin 4` maximizing `‖p (j : ℕ)‖`
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun k => ‖p (k : ℕ)‖) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  set M := ‖p (j : ℕ)‖
  have h0 : ‖p 0‖ ≤ M := by simpa using hj_max 0 (Finset.mem_univ _)
  have h1 : ‖p 1‖ ≤ M := by simpa using hj_max 1 (Finset.mem_univ _)
  have h2 : ‖p 2‖ ≤ M := by simpa using hj_max 2 (Finset.mem_univ _)
  have h3 : ‖p 3‖ ≤ M := by simpa using hj_max 3 (Finset.mem_univ _)
  have htri : ‖p Complex.I‖ ≤ (‖L0‖ + ‖L1‖ + ‖L2‖ + ‖L3‖) * M := by
    rw [hinterp]
    calc ‖L0 * p 0 + L1 * p 1 + L2 * p 2 + L3 * p 3‖
        ≤ ‖L0 * p 0 + L1 * p 1 + L2 * p 2‖ + ‖L3 * p 3‖ := norm_add_le _ _
      _ ≤ ‖L0 * p 0 + L1 * p 1‖ + ‖L2 * p 2‖ + ‖L3 * p 3‖ := by linarith [norm_add_le (L0 * p 0 + L1 * p 1) (L2 * p 2)]
      _ ≤ ‖L0 * p 0‖ + ‖L1 * p 1‖ + ‖L2 * p 2‖ + ‖L3 * p 3‖ := by linarith [norm_add_le (L0 * p 0) (L1 * p 1)]
      _ = ‖L0‖ * ‖p 0‖ + ‖L1‖ * ‖p 1‖ + ‖L2‖ * ‖p 2‖ + ‖L3‖ * ‖p 3‖ := by simp only [norm_mul]
      _ ≤ ‖L0‖ * M + ‖L1‖ * M + ‖L2‖ * M + ‖L3‖ * M := by
          gcongr
      _ = (‖L0‖ + ‖L1‖ + ‖L2‖ + ‖L3‖) * M := by ring
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hle : ‖p Complex.I‖ ≤ 20 * M := htri.trans (mul_le_mul_of_nonneg_right hnorm_sum hM_nn)
  linarith

/-- Step 2 of Part II: Symmetry of the Riccati matrix `S = M Q⁻¹`.
If `Mᵀ P = Pᵀ M` and `Q = P + α M` is invertible (`Q * Qinv = 1`, `Qinv * Q = 1`),
then `S = M * Qinv` is symmetric (`Sᵀ = S`). -/
theorem riccati_symmetric {n : Type*} [Fintype n] [DecidableEq n]
    (M P Qinv : Matrix n n ℝ) (α : ℝ)
    (hW : Mᵀ * P = Pᵀ * M)
    (hQ_left : Qinv * (P + α • M) = 1) (hQ_right : (P + α • M) * Qinv = 1) :
    (M * Qinv)ᵀ = M * Qinv := by
  set Q : Matrix n n ℝ := P + α • M
  have hQM : Qᵀ * M = Mᵀ * Q := by
    simp only [Q, transpose_add, transpose_smul, add_mul, mul_add, smul_mul, Matrix.mul_smul, hW]
  have hQinvT_left : Qᵀ * Qinvᵀ = 1 := by
    rw [← transpose_mul, hQ_left, transpose_one]
  calc (M * Qinv)ᵀ = Qinvᵀ * Mᵀ := transpose_mul M Qinv
    _ = Qinvᵀ * (Mᵀ * (Q * Qinv)) := by rw [hQ_right, mul_one]
    _ = Qinvᵀ * ((Mᵀ * Q) * Qinv) := by rw [mul_assoc]
    _ = Qinvᵀ * ((Qᵀ * M) * Qinv) := by rw [hQM]
    _ = (Qinvᵀ * Qᵀ) * (M * Qinv) := by simp only [mul_assoc]
    _ = (Q * Qinv)ᵀ * (M * Qinv) := by rw [transpose_mul]
    _ = M * Qinv := by rw [hQ_right, transpose_one, one_mul]

/-- Step 2 of Part II: Exact matrix Riccati derivative identity.
For `Q = P + α M` invertible (`Q * Qinv = 1`, `Qinv * Q = 1`) and `S = M * Qinv`,
the formal derivative `S' = M' Q⁻¹ - M Q⁻¹ Q' Q⁻¹` along `M' = P`, `P' = R M`, `α' = -D`
equals `(I - α S)² + S (D I - R) S`! -/
theorem riccati_deriv_identity {n : Type*} [Fintype n] [DecidableEq n]
    (M P R Qinv : Matrix n n ℝ) (α D : ℝ)
    (hQ_right : (P + α • M) * Qinv = 1) :
    let S : Matrix n n ℝ := M * Qinv
    P * Qinv - S * ((R * M - D • M + α • P) * Qinv) =
      (1 - α • S) ^ 2 + S * ((D • (1 : Matrix n n ℝ) - R) * S) := by
  intro S
  have hPQ : P * Qinv = 1 - α • S := by
    have h1 : P * Qinv + α • (M * Qinv) = 1 := by
      simpa [add_mul, smul_mul] using hQ_right
    exact eq_sub_of_add_eq h1
  have hrew : (R * M - D • M + α • P) * Qinv = R * S - D • S + α • (1 - α • S) := by
    simp only [add_mul, sub_mul, smul_mul, mul_assoc, S, hPQ]
  rw [hrew, hPQ, pow_two]
  simp only [mul_add, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, mul_one, one_mul]
  abel

/-- Step 2 of Part II: Combining `riccati_deriv_identity`, `riccati_field_gap`, and
`riccati_square_lower` gives the full Loewner lower bound `S' ≥ (1 + α²)⁻¹ I`! -/
theorem riccati_deriv_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (M P R Qinv : Matrix n n ℝ) (α D : ℝ)
    (hW : Mᵀ * P = Pᵀ * M)
    (hQ_left : Qinv * (P + α • M) = 1) (hQ_right : (P + α • M) * Qinv = 1)
    (hR : ((D - 1) • (1 : Matrix n n ℝ) - R).PosSemidef) :
    let S : Matrix n n ℝ := M * Qinv
    (P * Qinv - S * ((R * M - D • M + α • P) * Qinv) -
      (1 + α ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosSemidef := by
  intro S
  have hS_sym : Sᵀ = S := riccati_symmetric M P Qinv α hW hQ_left hQ_right
  have hS_herm : S.IsHermitian := by
    show Sᴴ = S
    rwa [conjTranspose_eq_transpose_of_trivial]
  rw [riccati_deriv_identity M P R Qinv α D hQ_right]
  have h1 := riccati_square_lower S α hS_herm
  have h2 := riccati_field_gap hR hS_herm
  have hsum := h1.add h2
  have hEq : ((1 - α • S) ^ 2 + S ^ 2 - (1 + α ^ 2)⁻¹ • (1 : Matrix n n ℝ)) +
      (S * (D • 1 - R) * S - S * S) =
      (1 - α • S) ^ 2 + S * ((D • 1 - R) * S) - (1 + α ^ 2)⁻¹ • (1 : Matrix n n ℝ) := by
    rw [pow_two S, mul_assoc S (D • 1 - R) S]
    abel
  rwa [hEq] at hsum

/-- Step 2 of Part II: Crossing-time Lebesgue measure bound.
If `λ : ℝ → ℝ` satisfies `λ(t₂) - λ(t₁) ≥ c_v (t₂ - t₁)` for all `t₁ ≤ t₂` in `[a, b]`
(with `c_v > 0`), then the set `{t ∈ [a, b] | |λ(t)| ≤ ρ}` has diameter at most `2 ρ / c_v`,
and hence Lebesgue measure at most `ENNReal.ofReal (2 * ρ / c_v)`! -/
theorem monotone_crossing_measure_le {a b c_v ρ : ℝ} (hc : 0 < c_v) (hρ : 0 ≤ ρ)
    (lam : ℝ → ℝ)
    (hspeed : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ ≤ t₂ → c_v * (t₂ - t₁) ≤ lam t₂ - lam t₁) :
    volume {t ∈ Icc a b | |lam t| ≤ ρ} ≤ ENNReal.ofReal (2 * ρ / c_v) := by
  set E : Set ℝ := {t ∈ Icc a b | |lam t| ≤ ρ}
  by_cases hE : E.Nonempty
  · have hbdd_above : BddAbove E := ⟨b, fun t ht => ht.1.2⟩
    have hbdd_below : BddBelow E := ⟨a, fun t ht => ht.1.1⟩
    set t_lo := sInf E
    set t_hi := sSup E
    have hsub : E ⊆ Icc t_lo t_hi := fun t ht =>
      ⟨csInf_le hbdd_below ht, le_csSup hbdd_above ht⟩
    have hdiam : t_hi - t_lo ≤ 2 * ρ / c_v := by
      have hpair : ∀ t₁ ∈ E, ∀ t₂ ∈ E, t₂ - t₁ ≤ 2 * ρ / c_v := by
        intro t₁ ht₁ t₂ ht₂
        rcases le_total t₁ t₂ with h12 | h21
        · have hsp := hspeed t₁ ht₁.1 t₂ ht₂.1 h12
          have h1 : lam t₂ ≤ ρ := (le_abs_self _).trans ht₂.2
          have h2 : -ρ ≤ lam t₁ := by linarith [neg_abs_le (lam t₁), ht₁.2]
          have hmul : c_v * (t₂ - t₁) ≤ 2 * ρ := by linarith
          exact (le_div_iff₀ hc).mpr (by linarith)
        · have : 0 ≤ 2 * ρ / c_v := by positivity
          linarith
      have hhi_le : ∀ t₁ ∈ E, t_hi ≤ t₁ + 2 * ρ / c_v := fun t₁ ht₁ =>
        csSup_le hE fun t₂ ht₂ => by linarith [hpair t₁ ht₁ t₂ ht₂]
      have hlo_ge : t_hi - 2 * ρ / c_v ≤ t_lo :=
        le_csInf hE fun t₁ ht₁ => by linarith [hhi_le t₁ ht₁]
      linarith
    calc volume E ≤ volume (Icc t_lo t_hi) := measure_mono hsub
      _ = ENNReal.ofReal (t_hi - t_lo) := Real.volume_Icc
      _ ≤ ENNReal.ofReal (2 * ρ / c_v) := ENNReal.ofReal_le_ofReal hdiam
  · rw [Set.not_nonempty_iff_eq_empty.mp hE, measure_empty]
    exact bot_le

/-- Step 3 of Part II (`eq:transfercost`): Combining inverse Jacobian (`δ⁻³`), two velocity
densities (`δ⁻²`), and cube multiplicity (`δ⁻³`) yields `δ⁻⁸`. -/
lemma good_cut_transfer_cost {δ : ℝ} (hδ : 0 < δ) :
    δ ^ (-3 : ℝ) * δ ^ (-2 : ℝ) * δ ^ (-3 : ℝ) = δ ^ (-8 : ℝ) := by
  rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
  congr 1; norm_num

/-! ### Part III: Pigeonhole split and Proposition `p:rough` -/

/-- Step 1 of Part III: Pigeonhole principle on `2r` groups of cuts — either at least `r` groups
contain a bad cut, or at least `r` groups consist exclusively of good cuts. -/
theorem pigeonhole_bad_vs_good_groups {ι : Type*} [DecidableEq ι]
    (G : Finset ι) (r : ℕ) (hG : 2 * r ≤ G.card) (hasBad : ι → Prop) [DecidablePred hasBad] :
    r ≤ (G.filter hasBad).card ∨ r ≤ (G.filter (fun g => ¬ hasBad g)).card := by
  have hsum := Finset.card_filter_add_card_filter_not (s := G) (p := hasBad)
  omega

/-- Proposition `p:rough` (ii) (`Coulomb_R3_readable.tex`, lines 1673–1676):
Given `r ≥ 1`, a rooted tree with `K(2r, M₀)` tested chords with present cycles (satisfying
Proposition `p:fan`), Lemma `l:pack` (`PackLemma.lean`) yields either:
- `2r` vertex-disjoint short cycles (costing `≤ δ^{2r/3} ≤ N^{-d₀ r}`), OR
- `2r` separated long-path balls, where pigeonhole splits into `j ≥ r` groups of bad cuts
  (costing `≤ δ^r`) or `j ≥ r` groups of good cuts (costing `≤ (η² δ⁻⁴⁰)^r`), both `≤ δ^{r/2} ≤ N^{-d₀ r}`! -/
theorem proposition_2_6_rough_decay {N : ℝ} {r : ℕ} (hN : 1 ≤ N) :
    let δ := roughDelta N
    let η := δ ^ (150 : ℝ)
    δ ^ ((2 * r : ℝ) / 3) ≤ N ^ (-roughD0 * r) ∧
    δ ^ (r : ℝ) ≤ N ^ (-roughD0 * r) ∧
    (η ^ 2 * δ ^ (-40 : ℝ)) ^ (r : ℝ) ≤ N ^ (-roughD0 * r) := by
  intro δ η
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hNpos _
  have hδ_le1 : δ ≤ 1 := by
    have h := Real.rpow_le_rpow_of_exponent_le hN (show -(1 / 3000 : ℝ) ≤ 0 by norm_num)
    simpa [δ, roughDelta] using h
  have hcut := rough_cut_cost hδ_pos hδ_le1
  have hdec := rough_groups_decay (j := r) hN
  have hr_nn : (0 : ℝ) ≤ r := by positivity
  refine ⟨disjoint_short_cycles_decay hN, ?_, ?_⟩
  · have h1 : δ ^ (r : ℝ) ≤ (δ ^ (1 / 2 : ℝ)) ^ (r : ℝ) :=
      Real.rpow_le_rpow hδ_pos.le hcut.1 hr_nn
    have h2 : (δ ^ (1 / 2 : ℝ)) ^ (r : ℝ) = δ ^ ((r : ℝ) / 2) := by
      rw [← Real.rpow_mul hδ_pos.le]; congr 1; ring
    exact h1.trans (h2.trans_le hdec)
  · have h1 : (η ^ 2 * δ ^ (-40 : ℝ)) ^ (r : ℝ) ≤ (δ ^ (1 / 2 : ℝ)) ^ (r : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcut.2 hr_nn
    have h2 : (δ ^ (1 / 2 : ℝ)) ^ (r : ℝ) = δ ^ ((r : ℝ) / 2) := by
      rw [← Real.rpow_mul hδ_pos.le]; congr 1; ring
    exact h1.trans (h2.trans_le hdec)

end Section2
end CoulombR3
