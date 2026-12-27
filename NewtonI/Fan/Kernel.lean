import NewtonI.Fan.Entry
/- Adapted from CoulombR3.Section2.FanBXZ. Here N is the actual particle count.
   The only assumptions on the two endpoints are separation and a sublevel bound. -/
open MeasureTheory Set
open scoped ENNReal
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Fan
noncomputable section
set_option maxHeartbeats 1200000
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

lemma kernel {X Y : ℝ → R3} {u b lam Cvol N : ℝ} (hN : 0 < N)
    (hCvol : 0 < Cvol) (hu : 0 ≤ u) (hb : 0 < b) (hlam : 0 < lam)
    (hc : ContinuousOn (fun t => ‖X t - Y t‖) (Icc 0 u))
    (hsep : ∀ t ∈ Icc 0 u, 0 < ‖X t - Y t‖)
    (hvol_le : ∀ p : ℝ, 0 < p → volume {t | t ∈ Icc 0 u ∧ ‖X t - Y t‖ ≤ p} ≤
       ENNReal.ofReal (Cvol * p * N ^ (1 / 3 : ℝ))) :
    BTest (Icc 0 u) b lam X Y ≤ ENNReal.ofReal (5*Cvol*N^(1/3:ℝ)/b) := by
  let J := Icc 0 u
  let r := fun t => ‖X t - Y t‖
  have hr_cont : ContinuousOn r J := hc
  have hz : 0 ∈ J := left_mem_Icc.mpr hu
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hJ_closed : IsClosed J := isClosed_Icc
  have hJ_compact : IsCompact J := isCompact_Icc
  have hclosed (p : ℝ) : IsClosed {t | t ∈ J ∧ r t ≤ p} := by
    have hpre := hr_cont.preimage_isClosed_of_isClosed hJ_closed (isClosed_Iic (a := p))
    convert hpre using 1
    ext t
    simp [mem_Iic]
  have hmeas_le (p : ℝ) : MeasurableSet {t | t ∈ J ∧ r t ≤ p} :=
    (hclosed p).measurableSet
  obtain ⟨R, hRmem⟩ := hJ_compact.bddAbove_image hr_cont
  have hR : ∀ t ∈ J, r t ≤ R := fun t ht =>
    mem_upperBounds.mp hRmem (r t) (mem_image_of_mem (r) ht)
  have hRpos : 0 < R := by
    have hpos := hsep 0 hz
    exact lt_of_lt_of_le hpos (hR 0 hz)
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
  have hrho_le_pow : ∀ t ∈ J, r t ≤ (2 : ℝ) ^ K * lam :=
    fun t ht => (hR t ht).trans hR_le
  have hshell_at (t : ℝ) (ht : t ∈ J) (hbig : lam < r t) :
      ∃ k ∈ Finset.range K, (2 : ℝ) ^ k * lam ≤ r t ∧
        r t ≤ (2 : ℝ) ^ (k + 1) * lam := by
    have hrho_pos : 0 < r t := hsep t ht
    have hratio_pos : 0 < r t / lam := div_pos hrho_pos hlam
    have hratio_gt : 1 < r t / lam := (one_lt_div hlam).mpr hbig
    set ℓ : ℝ := Real.logb 2 (r t / lam)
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
    have hpow_le : (2 : ℝ) ^ m ≤ r t / lam := by
      rw [← Real.rpow_natCast]
      calc (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ ℓ :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm_le_ℓ
        _ = r t / lam :=
          Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hratio_pos
    have hpow_hi : r t / lam ≤ (2 : ℝ) ^ (m + 1) := by
      have hlt : r t / lam < (2 : ℝ) ^ ((m : ℝ) + 1) := by
        calc r t / lam = (2 : ℝ) ^ ℓ :=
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
        have hle' : (2 : ℝ) ^ (K - 1) ≤ r t / lam :=
          hdown.trans (by simpa [hm_eq] using hpow_le)
        exact (le_div_iff₀ hlam).mp hle'
      · have hup : r t ≤ (2 : ℝ) ^ K * lam := hrho_le_pow t ht
        have hsucc : (2 : ℝ) ^ ((K - 1) + 1) = (2 : ℝ) ^ K := by
          rw [Nat.sub_add_cancel hKpos]
        simpa [hsucc] using hup
  let N3 : ℝ := N ^ (1 / 3 : ℝ)
  have hN3_pos : 0 < N3 := by
    dsimp only [N3]
    exact Real.rpow_pos_of_pos hN _
  have hbase_nn : 0 ≤ Cvol * N3 / lam :=
    div_nonneg (mul_nonneg hCvol.le hN3_pos.le) hlam.le
  have hshell_nn (k : ℕ) : 0 ≤ Cvol * N3 * (2 * ((1 : ℝ) / 2) ^ k) / lam := by
    have hpow : 0 ≤ ((1 : ℝ) / 2) ^ k := pow_nonneg (by norm_num) k
    exact div_nonneg (mul_nonneg (mul_nonneg hCvol.le hN3_pos.le)
      (mul_nonneg (by norm_num) hpow)) hlam.le
  let inner : Set ℝ := {t | t ∈ J ∧ r t ≤ lam}
  let band : ℕ → Set ℝ := fun k =>
    {t | t ∈ J ∧ r t ≤ (2 : ℝ) ^ (k + 1) * lam}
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
  have hpoint : ∀ t ∈ J,
      ENNReal.ofReal (((lam + r t) ^ 2)⁻¹) ≤
        term0 t + ∑ k ∈ Finset.range K, term k t := by
    intro t ht
    have hrho_pos : 0 < r t := hsep t ht
    have hden_pos : 0 < lam + r t := by linarith
    by_cases hbig : lam < r t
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
      have hval : ENNReal.ofReal (((lam + r t) ^ 2)⁻¹) ≤ cShell k := by
        have hbase : (2 : ℝ) ^ k * lam ≤ lam + r t :=
          le_trans hlo (le_add_of_nonneg_left hlam.le)
        have hpos_shell : 0 < (2 : ℝ) ^ k * lam := by positivity
        have hinv : (lam + r t)⁻¹ ≤ ((2 : ℝ) ^ k * lam)⁻¹ :=
          (inv_le_inv₀ hden_pos hpos_shell).mpr hbase
        have hsq : ((lam + r t) ^ 2)⁻¹ ≤ (((2 : ℝ) ^ k * lam) ^ 2)⁻¹ := by
          rw [← inv_pow, ← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hden_pos.le) hinv 2
        exact ENNReal.ofReal_le_ofReal hsq
      exact hval.trans hterm_le
    · have hsmall : r t ≤ lam := not_lt.mp hbig
      have hone : term0 t = cInner := by
        have ht_inner : t ∈ inner := ⟨ht, hsmall⟩
        simp [term0, ht_inner]
      have hval : ENNReal.ofReal (((lam + r t) ^ 2)⁻¹) ≤ cInner := by
        have hbase : lam ≤ lam + r t := le_add_of_nonneg_right hrho_pos.le
        have hinv : (lam + r t)⁻¹ ≤ lam⁻¹ :=
          (inv_le_inv₀ hden_pos hlam).mpr hbase
        have hsq : ((lam + r t) ^ 2)⁻¹ ≤ (lam ^ 2)⁻¹ := by
          rw [← inv_pow, ← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hden_pos.le) hinv 2
        exact ENNReal.ofReal_le_ofReal hsq
      have hrest : 0 ≤ ∑ k ∈ Finset.range K, term k t :=
        Finset.sum_nonneg fun _ _ => zero_le
      calc ENNReal.ofReal (((lam + r t) ^ 2)⁻¹) ≤ cInner := hval
        _ = term0 t := hone.symm
        _ ≤ term0 t + ∑ k ∈ Finset.range K, term k t := le_add_of_nonneg_right hrest
  have hg_meas : Measurable (fun t => term0 t + ∑ k ∈ Finset.range K, term k t) :=
    hterm0_meas.add (Finset.measurable_sum (Finset.range K) fun k _ => hterm_meas k)
  have hint_dom : ∫⁻ t in J, ENNReal.ofReal (((lam + r t) ^ 2)⁻¹) ≤
      ∫⁻ t in J, term0 t + ∑ k ∈ Finset.range K, term k t :=
    setLIntegral_mono hg_meas hpoint
  have hsplit : ∫⁻ t in J, term0 t + ∑ k ∈ Finset.range K, term k t =
      (∫⁻ t in J, term0 t) + ∑ k ∈ Finset.range K, ∫⁻ t in J, term k t := by
    rw [lintegral_add_left hterm0_meas, setLIntegral_sum_range hterm_meas]
  have hconst_mul {c : ENNReal} {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ J) :
      ∫⁻ t in J, c * s.indicator (fun _ => (1 : ENNReal)) t =
        c * volume s := by
    have hind : (fun t => c * s.indicator (fun _ => (1 : ENNReal)) t) =
        s.indicator (fun _ => c) := by
      ext t
      by_cases ht : t ∈ s
      · simp [ht]
      · simp [ht]
    rw [hind, setLIntegral_indicator hs, inter_eq_self_of_subset_left hsub]
    exact setLIntegral_const s c
  have hinner_sub : inner ⊆ J := fun _ ht => ht.1
  have hband_sub : ∀ k, band k ⊆ J := fun _ _ ht => ht.1
  have hinner_int : ∫⁻ t in J, term0 t =
      cInner * volume inner :=
    hconst_mul (hmeas_le lam) hinner_sub
  have hshell_int : ∀ k, ∫⁻ t in J, term k t =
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
  have hsum_shell : ∑ k ∈ Finset.range K, ∫⁻ t in J, term k t ≤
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
  have hint_real : ∫⁻ t in J, ENNReal.ofReal (((lam + r t) ^ 2)⁻¹) ≤
      ENNReal.ofReal (5 * Cvol * N3 / lam) := by
    calc ∫⁻ t in J, ENNReal.ofReal (((lam + r t) ^ 2)⁻¹)
        ≤ (∫⁻ t in J, term0 t) + ∑ k ∈ Finset.range K, ∫⁻ t in J, term k t := by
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
  have hintegrand : ∫⁻ t in J, BIntegrand lam X Y t ≤
      ENNReal.ofReal (5 * Cvol * N3 / lam) := by
    unfold BIntegrand
    exact hint_real
  unfold BTest
  calc ENNReal.ofReal (lam / b) * ∫⁻ t in J, BIntegrand lam X Y t
      ≤ ENNReal.ofReal (lam / b) * ENNReal.ofReal (5 * Cvol * N3 / lam) :=
        mul_le_mul_of_nonneg_left hintegrand
          (show 0 ≤ ENNReal.ofReal (lam / b) from zero_le)
    _ = ENNReal.ofReal ((lam / b) * (5 * Cvol * N3 / lam)) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ lam / b)]
    _ = ENNReal.ofReal (5 * Cvol * N3 / b) := by
        congr 1
        field_simp [hlam_ne, ne_of_gt hb]
    _ = ENNReal.ofReal (5 * Cvol * N ^ (1 / 3 : ℝ) / b) := by
        simp [N3]

end
end NewtonI.Fan
