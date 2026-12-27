import CoulombR3.Section2.FanPresent
import CoulombR3.Section2.Kernels

/-!
# Endpoint kernel bound `eq:BXZ`

On one interacting test group, `q ≳ N^{-1/3}` and `testGroup_close_volume` bound the time
spent at separation `r ≤ p` by `O(p N^{1/3})`. Dyadic summation in the radius then gives
`λ ∫ (λ + r)^{-2} dt ≲ N^{1/3}`, hence
`B_λ(X, Z) ≤ C N^{1/3} / b` for every `λ > 0`.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section2

open Section1

set_option autoImplicit false

private lemma inner_kernel_coeff {C lam N3 : ℝ} (hlam : lam ≠ 0) :
    (lam ^ 2)⁻¹ * (C * lam * N3) = C * N3 / lam := by
  field_simp [hlam]

private lemma shell_kernel_coeff {C lam N3 : ℝ} (k : ℕ) (hlam : lam ≠ 0) :
    (((2 : ℝ) ^ k * lam) ^ 2)⁻¹ * (C * ((2 : ℝ) ^ (k + 1) * lam) * N3) =
      C * N3 * (2 * ((1 : ℝ) / 2) ^ k) / lam := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hk : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k h2
  have hsucc : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by
    rw [pow_succ]
  have hinv : ((1 : ℝ) / 2) ^ k = ((2 : ℝ) ^ k)⁻¹ := by
    rw [one_div, inv_pow]
  calc
    (((2 : ℝ) ^ k * lam) ^ 2)⁻¹ * (C * ((2 : ℝ) ^ (k + 1) * lam) * N3)
        = C * N3 * ((2 : ℝ) ^ (k + 1) * lam) / ((2 : ℝ) ^ k * lam) ^ 2 := by
          field_simp [hk, hlam]
      _ = C * N3 * ((2 : ℝ) ^ k * 2 * lam) / ((2 : ℝ) ^ k * lam) ^ 2 := by
          rw [hsucc]
      _ = C * N3 * 2 / ((2 : ℝ) ^ k * lam) := by
          field_simp [hk, hlam]
      _ = C * N3 * (2 * ((2 : ℝ) ^ k)⁻¹) / lam := by
          field_simp [hk, hlam]
      _ = C * N3 * (2 * ((1 : ℝ) / 2) ^ k) / lam := by
          rw [hinv]

private lemma fan_shell_geom (K : ℕ) :
    (1 : ℝ) + ∑ k ∈ Finset.range K, 2 * ((1 : ℝ) / 2) ^ k ≤ 5 := by
  have hsum : ∑ k ∈ Finset.range K, ((1 : ℝ) / 2) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1)]
    have hr : ((1 : ℝ) / 2) - 1 = -(1 / 2) := by norm_num
    rw [hr, div_eq_mul_inv]
    have hinv : (-(1 / 2 : ℝ))⁻¹ = -2 := by norm_num
    rw [hinv]
    have hre : (((1 : ℝ) / 2) ^ K - 1) * -2 = 2 * (1 - ((1 : ℝ) / 2) ^ K) := by ring
    rw [hre]
    have hrest : 0 ≤ ((1 : ℝ) / 2) ^ K := by positivity
    linarith
  have hmul : ∑ k ∈ Finset.range K, 2 * ((1 : ℝ) / 2) ^ k =
      2 * ∑ k ∈ Finset.range K, ((1 : ℝ) / 2) ^ k := by
    rw [Finset.mul_sum]
  linarith

private lemma setLIntegral_sum_range {s : Set ℝ} {K : ℕ} {term : ℕ → ℝ → ENNReal}
    (hmeas : ∀ k, Measurable (term k)) :
    ∫⁻ t in s, (∑ k ∈ Finset.range K, term k t) ∂volume =
      ∑ k ∈ Finset.range K, ∫⁻ t in s, term k t ∂volume := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp_rw [Finset.sum_range_succ]
    have hsum : Measurable (fun t => ∑ k ∈ Finset.range K, term k t) :=
      Finset.measurable_sum (Finset.range K) fun k _ => hmeas k
    rw [lintegral_add_left hsum, ih]

/-- `\cB_λ` of two trajectories in one test group is `O(N^{1/3} / b)` (`eq:BXZ`). -/
theorem testGroup_BTest_le (k_star : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k),
        TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
        ∀ i j, TG.sim i j →
          ∀ b lam : ℝ, 0 < b → 0 < lam →
            BTest TG.J b lam (TG.x i) (TG.x j) ≤
              ENNReal.ofReal (C * TG.N ^ (1 / 3 : ℝ) / b) := by
  obtain ⟨Cvol, hCvol, hvol⟩ :=
    testGroup_close_volume k_star L₀ G C₀ Emax hL₀ hG hC₀ hEmax
  refine ⟨5 * Cvol, by linarith, ?_⟩
  intro k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim b lam hb hlam
  classical
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hr_cont : ContinuousOn (TG.r i j) TG.J :=
    ((TG.hx_cont i).sub (TG.hx_cont j)).norm
  have hJ_closed : IsClosed TG.J := by
    rw [GroupSystem.J]
    exact isClosed_Icc
  have hJ_compact : IsCompact TG.J := by
    rw [GroupSystem.J]
    exact isCompact_Icc
  have hclosed (p : ℝ) : IsClosed {t | t ∈ TG.J ∧ TG.r i j t ≤ p} := by
    have hpre := hr_cont.preimage_isClosed_of_isClosed hJ_closed (isClosed_Iic (a := p))
    convert hpre using 1
    ext t
    simp [mem_Iic]
  have hmeas_le (p : ℝ) : MeasurableSet {t | t ∈ TG.J ∧ TG.r i j t ≤ p} :=
    (hclosed p).measurableSet
  have hvol_le (p : ℝ) (hp : 0 < p) :
      volume {t | t ∈ TG.J ∧ TG.r i j t ≤ p} ≤
        ENNReal.ofReal (Cvol * p * TG.N ^ (1 / 3 : ℝ)) :=
    hvol k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim p hp
  obtain ⟨R, hRmem⟩ := hJ_compact.bddAbove_image hr_cont
  have hR : ∀ t ∈ TG.J, TG.r i j t ≤ R := fun t ht =>
    mem_upperBounds.mp hRmem (TG.r i j t) (mem_image_of_mem (TG.r i j) ht)
  have hRpos : 0 < R := by
    have hpos := TG.hsep i j hsim.1 hsim.2 0 TG.zero_mem_J
    exact lt_of_lt_of_le hpos (hR 0 TG.zero_mem_J)
  obtain ⟨K, hK⟩ := exists_nat_ge (Real.logb 2 (R / lam))
  have hR_le : R ≤ (2 : ℝ) ^ K * lam := by
    have hratio : 0 < R / lam := div_pos hRpos hlam
    have hlog : R / lam ≤ (2 : ℝ) ^ (K : ℝ) := by
      calc R / lam = (2 : ℝ) ^ Real.logb 2 (R / lam) :=
          (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hratio).symm
        _ ≤ (2 : ℝ) ^ (K : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hK
    rw [Real.rpow_natCast] at hlog
    exact (div_le_iff₀ hlam).mp hlog
  have hrho_le_pow : ∀ t ∈ TG.J, TG.r i j t ≤ (2 : ℝ) ^ K * lam :=
    fun t ht => (hR t ht).trans hR_le
  have hshell_at (t : ℝ) (ht : t ∈ TG.J) (hbig : lam < TG.r i j t) :
      ∃ k ∈ Finset.range K, (2 : ℝ) ^ k * lam ≤ TG.r i j t ∧
        TG.r i j t ≤ (2 : ℝ) ^ (k + 1) * lam := by
    have hrho_pos : 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2 t ht
    have hratio_pos : 0 < TG.r i j t / lam := div_pos hrho_pos hlam
    have hratio_gt : 1 < TG.r i j t / lam := (one_lt_div hlam).mpr hbig
    set ℓ : ℝ := Real.logb 2 (TG.r i j t / lam)
    have hℓ_pos : 0 < ℓ := by
      unfold ℓ Real.logb
      exact div_pos (Real.log_pos hratio_gt) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    have hℓ_le : ℓ ≤ (K : ℝ) := by
      have hmono : ℓ ≤ Real.logb 2 (R / lam) := by
        unfold ℓ Real.logb
        exact div_le_div_of_nonneg_right
          (Real.log_le_log hratio_pos
            (div_le_div_of_nonneg_right (hR t ht) hlam.le))
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
      exact hmono.trans hK
    set m : ℕ := Nat.floor ℓ
    have hm_le_ℓ : (m : ℝ) ≤ ℓ := Nat.floor_le hℓ_pos.le
    have hℓ_lt : ℓ < (m : ℝ) + 1 := Nat.lt_floor_add_one ℓ
    have hm_le_K : m ≤ K := by
      have : (m : ℝ) ≤ (K : ℝ) := hm_le_ℓ.trans hℓ_le
      exact_mod_cast this
    have hpow_le : (2 : ℝ) ^ m ≤ TG.r i j t / lam := by
      rw [← Real.rpow_natCast]
      calc (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ ℓ :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm_le_ℓ
        _ = TG.r i j t / lam :=
          Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hratio_pos
    have hpow_hi : TG.r i j t / lam ≤ (2 : ℝ) ^ (m + 1) := by
      have hlt : TG.r i j t / lam < (2 : ℝ) ^ ((m : ℝ) + 1) := by
        calc TG.r i j t / lam = (2 : ℝ) ^ ℓ :=
            (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hratio_pos).symm
          _ < (2 : ℝ) ^ ((m : ℝ) + 1) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hℓ_lt
      have hcast : (2 : ℝ) ^ ((m : ℝ) + 1) = (2 : ℝ) ^ (m + 1) := by
        rw [← Real.rpow_natCast]
        congr 1
        push_cast
        ring
      exact hlt.le.trans_eq hcast
    by_cases hm : m < K
    · refine ⟨m, Finset.mem_range.mpr hm, ?_, ?_⟩
      · exact (le_div_iff₀ hlam).mp hpow_le
      · exact (div_le_iff₀ hlam).mp hpow_hi
    · have hm_eq : m = K := le_antisymm hm_le_K (not_lt.mp hm)
      have hKpos : 0 < K := by
        by_contra h
        have hK0 : K = 0 := Nat.eq_zero_of_not_pos h
        have : ℓ ≤ 0 := by simpa [hK0] using hℓ_le
        linarith
      have hk_lt : K - 1 < K := Nat.sub_lt hKpos zero_lt_one
      refine ⟨K - 1, Finset.mem_range.mpr hk_lt, ?_, ?_⟩
      · have hdown : (2 : ℝ) ^ (K - 1) ≤ (2 : ℝ) ^ K :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le K 1)
        have hle' : (2 : ℝ) ^ (K - 1) ≤ TG.r i j t / lam :=
          hdown.trans (by simpa [hm_eq] using hpow_le)
        exact (le_div_iff₀ hlam).mp hle'
      · have hup : TG.r i j t ≤ (2 : ℝ) ^ K * lam := hrho_le_pow t ht
        have hsucc : (2 : ℝ) ^ ((K - 1) + 1) = (2 : ℝ) ^ K := by
          rw [Nat.sub_add_cancel hKpos]
        simpa [hsucc] using hup
  let N3 : ℝ := TG.N ^ (1 / 3 : ℝ)
  have hN3_pos : 0 < N3 := by
    dsimp only [N3]
    exact Real.rpow_pos_of_pos TG.hN _
  have hbase_nn : 0 ≤ Cvol * N3 / lam :=
    div_nonneg (mul_nonneg hCvol.le hN3_pos.le) hlam.le
  have hshell_nn (k : ℕ) : 0 ≤ Cvol * N3 * (2 * ((1 : ℝ) / 2) ^ k) / lam := by
    have hpow : 0 ≤ ((1 : ℝ) / 2) ^ k := pow_nonneg (by norm_num) k
    exact div_nonneg (mul_nonneg (mul_nonneg hCvol.le hN3_pos.le)
      (mul_nonneg (by norm_num) hpow)) hlam.le
  let inner : Set ℝ := {t | t ∈ TG.J ∧ TG.r i j t ≤ lam}
  let band : ℕ → Set ℝ := fun k =>
    {t | t ∈ TG.J ∧ TG.r i j t ≤ (2 : ℝ) ^ (k + 1) * lam}
  let cInner : ENNReal := ENNReal.ofReal ((lam ^ 2)⁻¹)
  let cShell : ℕ → ENNReal := fun k => ENNReal.ofReal ((((2 : ℝ) ^ k * lam) ^ 2)⁻¹)
  let term0 : ℝ → ENNReal := fun t => cInner * inner.indicator (fun _ => (1 : ENNReal)) t
  let term : ℕ → ℝ → ENNReal := fun k t =>
    cShell k * (band k).indicator (fun _ => (1 : ENNReal)) t
  have hterm0_meas : Measurable term0 :=
    measurable_const.mul ((measurable_const : Measurable fun _ : ℝ => (1 : ENNReal)).indicator
      (hmeas_le lam))
  have hterm_meas : ∀ k, Measurable (term k) := fun k =>
    measurable_const.mul ((measurable_const : Measurable fun _ : ℝ => (1 : ENNReal)).indicator
      (hmeas_le ((2 : ℝ) ^ (k + 1) * lam)))
  have hpoint : ∀ t ∈ TG.J,
      ENNReal.ofReal (((lam + TG.r i j t) ^ 2)⁻¹) ≤
        term0 t + ∑ k ∈ Finset.range K, term k t := by
    intro t ht
    have hrho_pos : 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2 t ht
    have hden_pos : 0 < lam + TG.r i j t := by linarith
    by_cases hbig : lam < TG.r i j t
    · obtain ⟨k, hk, hlo, hhi⟩ := hshell_at t ht hbig
      have hone : term k t = cShell k := by
        have ht_band : t ∈ band k := ⟨ht, hhi⟩
        simp [term, ht_band]
      have hterm_le : cShell k ≤ term0 t + ∑ n ∈ Finset.range K, term n t := by
        have hnn : ∀ n ∈ Finset.range K, 0 ≤ term n t := fun _ _ => zero_le
        have hsingle : term k t ≤ ∑ n ∈ Finset.range K, term n t :=
          Finset.single_le_sum hnn hk
        have hrest : 0 ≤ term0 t := zero_le
        calc cShell k = term k t := hone.symm
          _ ≤ ∑ n ∈ Finset.range K, term n t := hsingle
          _ ≤ term0 t + ∑ n ∈ Finset.range K, term n t := le_add_of_nonneg_left hrest
      have hval : ENNReal.ofReal (((lam + TG.r i j t) ^ 2)⁻¹) ≤ cShell k := by
        have hbase : (2 : ℝ) ^ k * lam ≤ lam + TG.r i j t :=
          le_trans hlo (le_add_of_nonneg_left hlam.le)
        have hpos_shell : 0 < (2 : ℝ) ^ k * lam := by positivity
        have hinv : (lam + TG.r i j t)⁻¹ ≤ ((2 : ℝ) ^ k * lam)⁻¹ :=
          (inv_le_inv₀ hden_pos hpos_shell).mpr hbase
        have hsq : ((lam + TG.r i j t) ^ 2)⁻¹ ≤ (((2 : ℝ) ^ k * lam) ^ 2)⁻¹ := by
          rw [← inv_pow, ← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hden_pos.le) hinv 2
        exact ENNReal.ofReal_le_ofReal hsq
      exact hval.trans hterm_le
    · have hsmall : TG.r i j t ≤ lam := not_lt.mp hbig
      have hone : term0 t = cInner := by
        have ht_inner : t ∈ inner := ⟨ht, hsmall⟩
        simp [term0, ht_inner]
      have hval : ENNReal.ofReal (((lam + TG.r i j t) ^ 2)⁻¹) ≤ cInner := by
        have hbase : lam ≤ lam + TG.r i j t := le_add_of_nonneg_right hrho_pos.le
        have hinv : (lam + TG.r i j t)⁻¹ ≤ lam⁻¹ :=
          (inv_le_inv₀ hden_pos hlam).mpr hbase
        have hsq : ((lam + TG.r i j t) ^ 2)⁻¹ ≤ (lam ^ 2)⁻¹ := by
          rw [← inv_pow, ← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hden_pos.le) hinv 2
        exact ENNReal.ofReal_le_ofReal hsq
      have hrest : 0 ≤ ∑ k ∈ Finset.range K, term k t :=
        Finset.sum_nonneg fun _ _ => zero_le
      calc ENNReal.ofReal (((lam + TG.r i j t) ^ 2)⁻¹) ≤ cInner := hval
        _ = term0 t := hone.symm
        _ ≤ term0 t + ∑ k ∈ Finset.range K, term k t := le_add_of_nonneg_right hrest
  have hg_meas : Measurable (fun t => term0 t + ∑ k ∈ Finset.range K, term k t) :=
    hterm0_meas.add (Finset.measurable_sum (Finset.range K) fun k _ => hterm_meas k)
  have hint_dom : ∫⁻ t in TG.J, ENNReal.ofReal (((lam + TG.r i j t) ^ 2)⁻¹) ≤
      ∫⁻ t in TG.J, term0 t + ∑ k ∈ Finset.range K, term k t :=
    setLIntegral_mono hg_meas hpoint
  have hsplit : ∫⁻ t in TG.J, term0 t + ∑ k ∈ Finset.range K, term k t =
      (∫⁻ t in TG.J, term0 t) + ∑ k ∈ Finset.range K, ∫⁻ t in TG.J, term k t := by
    rw [lintegral_add_left hterm0_meas, setLIntegral_sum_range hterm_meas]
  have hconst_mul {c : ENNReal} {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ TG.J) :
      ∫⁻ t in TG.J, c * s.indicator (fun _ => (1 : ENNReal)) t =
        c * volume s := by
    have hind : (fun t => c * s.indicator (fun _ => (1 : ENNReal)) t) =
        s.indicator (fun _ => c) := by
      ext t
      by_cases ht : t ∈ s
      · simp [ht]
      · simp [ht]
    rw [hind, setLIntegral_indicator hs, inter_eq_self_of_subset_left hsub]
    exact setLIntegral_const s c
  have hinner_sub : inner ⊆ TG.J := fun _ ht => ht.1
  have hband_sub : ∀ k, band k ⊆ TG.J := fun _ _ ht => ht.1
  have hinner_int : ∫⁻ t in TG.J, term0 t =
      cInner * volume inner :=
    hconst_mul (hmeas_le lam) hinner_sub
  have hshell_int : ∀ k, ∫⁻ t in TG.J, term k t =
      cShell k * volume (band k) :=
    fun k => hconst_mul (hmeas_le ((2 : ℝ) ^ (k + 1) * lam)) (hband_sub k)
  have hinner_real : cInner * volume inner ≤
      ENNReal.ofReal (Cvol * N3 / lam) := by
    have hle := hvol_le lam hlam
    have hc0 : 0 ≤ cInner := zero_le
    have hmul := mul_le_mul_of_nonneg_left hle hc0
    refine hmul.trans ?_
    rw [show cInner = ENNReal.ofReal ((lam ^ 2)⁻¹) from rfl,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (lam ^ 2)⁻¹)]
    apply ENNReal.ofReal_le_ofReal
    rw [inner_kernel_coeff hlam_ne]
  have hshell_real : ∀ k, cShell k * volume (band k) ≤
      ENNReal.ofReal (Cvol * N3 * (2 * ((1 : ℝ) / 2) ^ k) / lam) := by
    intro k
    have hp : 0 < (2 : ℝ) ^ (k + 1) * lam := by positivity
    have hle := hvol_le ((2 : ℝ) ^ (k + 1) * lam) hp
    have hc0 : 0 ≤ cShell k := zero_le
    have hmul := mul_le_mul_of_nonneg_left hle hc0
    refine hmul.trans ?_
    rw [show cShell k = ENNReal.ofReal ((((2 : ℝ) ^ k * lam) ^ 2)⁻¹) from rfl,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (((2 : ℝ) ^ k * lam) ^ 2)⁻¹)]
    apply ENNReal.ofReal_le_ofReal
    rw [shell_kernel_coeff k hlam_ne]
  have hsum_shell : ∑ k ∈ Finset.range K, ∫⁻ t in TG.J, term k t ≤
      ENNReal.ofReal (∑ k ∈ Finset.range K, Cvol * N3 * (2 * ((1 : ℝ) / 2) ^ k) / lam) := by
    rw [Finset.sum_congr rfl (fun k _ => hshell_int k)]
    refine (Finset.sum_le_sum fun k _ => hshell_real k).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hshell_nn k)]
  have hsum_real : Cvol * N3 / lam +
      ∑ k ∈ Finset.range K, Cvol * N3 * (2 * ((1 : ℝ) / 2) ^ k) / lam ≤
      5 * Cvol * N3 / lam := by
    have hfac : Cvol * N3 / lam +
        ∑ k ∈ Finset.range K, Cvol * N3 * (2 * ((1 : ℝ) / 2) ^ k) / lam =
        (Cvol * N3 / lam) * (1 + ∑ k ∈ Finset.range K, 2 * ((1 : ℝ) / 2) ^ k) := by
      have hsum : ∑ k ∈ Finset.range K, Cvol * N3 * (2 * ((1 : ℝ) / 2) ^ k) / lam =
          (Cvol * N3 / lam) * ∑ k ∈ Finset.range K, 2 * ((1 : ℝ) / 2) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hsum]
      ring
    rw [hfac]
    exact (mul_le_mul_of_nonneg_left (fan_shell_geom K) hbase_nn).trans_eq (by ring)
  have hint_real : ∫⁻ t in TG.J, ENNReal.ofReal (((lam + TG.r i j t) ^ 2)⁻¹) ≤
      ENNReal.ofReal (5 * Cvol * N3 / lam) := by
    calc ∫⁻ t in TG.J, ENNReal.ofReal (((lam + TG.r i j t) ^ 2)⁻¹)
        ≤ (∫⁻ t in TG.J, term0 t) + ∑ k ∈ Finset.range K, ∫⁻ t in TG.J, term k t := by
          rw [← hsplit]
          exact hint_dom
      _ ≤ ENNReal.ofReal (Cvol * N3 / lam) +
          ENNReal.ofReal (∑ k ∈ Finset.range K,
            Cvol * N3 * (2 * ((1 : ℝ) / 2) ^ k) / lam) :=
          add_le_add (hinner_int.symm ▸ hinner_real) hsum_shell
      _ = ENNReal.ofReal (Cvol * N3 / lam +
          ∑ k ∈ Finset.range K, Cvol * N3 * (2 * ((1 : ℝ) / 2) ^ k) / lam) := by
          rw [ENNReal.ofReal_add hbase_nn (Finset.sum_nonneg fun k _ => hshell_nn k)]
      _ ≤ ENNReal.ofReal (5 * Cvol * N3 / lam) := ENNReal.ofReal_le_ofReal hsum_real
  have hintegrand : ∫⁻ t in TG.J, BIntegrand lam (TG.x i) (TG.x j) t ≤
      ENNReal.ofReal (5 * Cvol * N3 / lam) := by
    unfold BIntegrand
    simpa [GroupSystem.r] using hint_real
  unfold BTest
  calc ENNReal.ofReal (lam / b) * ∫⁻ t in TG.J, BIntegrand lam (TG.x i) (TG.x j) t
      ≤ ENNReal.ofReal (lam / b) * ENNReal.ofReal (5 * Cvol * N3 / lam) :=
        mul_le_mul_of_nonneg_left hintegrand
          (show 0 ≤ ENNReal.ofReal (lam / b) from zero_le)
    _ = ENNReal.ofReal ((lam / b) * (5 * Cvol * N3 / lam)) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ lam / b)]
    _ = ENNReal.ofReal (5 * Cvol * N3 / b) := by
        congr 1
        field_simp [hlam_ne, ne_of_gt hb]
    _ = ENNReal.ofReal (5 * Cvol * TG.N ^ (1 / 3 : ℝ) / b) := by
        simp [N3]

/-- A uniform bound on `\cB_λ` upgrades Lemma `l:path` to a numeric path expectation. -/
theorem pathExpectation_le_of_BTest_le
    (B : ExtendedBackground) {J : Set ℝ} (hJ_meas : MeasurableSet J)
    (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b L R0 K : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0) (hK : 0 ≤ K)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) (hZ_bdd : ∀ t ∈ J, ‖Zpos t‖ ≤ R0)
    {k : ℕ} (hk : 1 ≤ k) {p q : Fin (k + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i)
    (hB : ∀ lam, lam ∈ Icc b 1 → BTest J b lam Xpos Zpos ≤ ENNReal.ofReal K) :
    B.pathExpectation J C3 Xpos Xvel Zpos Zvel k p q ≤
      ENNReal.ofReal (B.C_path C3 L R0 k * K) := by
  have hle := B.lemma_2_3_path hJ_meas hJ_sub hC3 hb hb1 hL hR0 hXpos hXvel hZpos hZvel
    hZ_lip hX_bdd hZ_bdd hk hp hq hq1 hpq
  have hsup : ⨆ lam, ⨆ (_ : lam ∈ Icc b 1), BTest J b lam Xpos Zpos ≤ ENNReal.ofReal K :=
    iSup₂_le hB
  have hCnn : 0 ≤ B.C_path C3 L R0 k := by
    unfold ExtendedBackground.C_path
    exact mul_nonneg (B.C_WW_nonneg hC3) (pow_nonneg B.C_mixed_nonneg _)
  have hfac : 0 ≤ ENNReal.ofReal (B.C_path C3 L R0 k) := zero_le
  calc B.pathExpectation J C3 Xpos Xvel Zpos Zvel k p q
      ≤ ENNReal.ofReal (B.C_path C3 L R0 k) *
          ⨆ lam, ⨆ (_ : lam ∈ Icc b 1), BTest J b lam Xpos Zpos := hle
    _ ≤ ENNReal.ofReal (B.C_path C3 L R0 k) * ENNReal.ofReal K :=
        mul_le_mul_of_nonneg_left hsup hfac
    _ = ENNReal.ofReal (B.C_path C3 L R0 k * K) := by
        rw [← ENNReal.ofReal_mul hCnn]

end Section2
end CoulombR3
