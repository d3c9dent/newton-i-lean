import CoulombR3.Section1.Weights

/-!
# Section 1.2.2: Block Weights and the Secant Estimate

This file formalizes Section 1.2.2 of `Coulomb_R3_readable.tex`:
- Block decomposition `J_l`, `J_l^s`, block weights `w_l(s)` and total weight `w(s)` \eqref{eq:w}.
- Trace bounds \eqref{eq:trace}: `(sup_{[0,s]} r⁻¹)² ≤ C A₀ N L w(s)` and `I([0,s]) ≤ C √(A₀ L w(s) / N)`.
- Pointwise secant matrix identity `A(y, ỹ)` and operator norm bound `|K(y) - K(ỹ)| / N ≤ k(t) |y - ỹ|`.
- Lemma 1.3 (`l:secant`, \eqref{eq:secant}): blockwise integral bound on `∫_{J_l^s} k(t) dt`.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace CoulombR3
namespace Section1

open TestGroup

/-! ### Block decomposition and weights (`eq:w`) -/

/-- Number of dyadic-log time blocks `m = ⌈log N⌉`. -/
noncomputable def blockCount (N : ℝ) : ℕ :=
  Nat.ceil (Real.log N)

/-- Block length `ℓ = T / m`. -/
noncomputable def blockLen (T N : ℝ) : ℝ :=
  T / (blockCount N : ℝ)

/-- The `l`-th time block `J_l = [(l-1)ℓ, lℓ]` (for `1 ≤ l ≤ m`). -/
noncomputable def blockSet (T N : ℝ) (l : ℕ) : Set ℝ :=
  Icc (((l - 1 : ℕ) : ℝ) * blockLen T N) ((l : ℝ) * blockLen T N)

/-- Truncated `l`-th time block `J_l^s = J_l ∩ [0, s]`. -/
noncomputable def blockTrunc (T N s : ℝ) (l : ℕ) : Set ℝ :=
  blockSet T N l ∩ Icc 0 s

lemma one_lt_log_of_three_le {N : ℝ} (hN : 3 ≤ N) : 1 < Real.log N := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he
    _ ≤ Real.log N := Real.log_le_log (by norm_num) hN

lemma log_pos_of_three_le {N : ℝ} (hN : 3 ≤ N) : 0 < Real.log N :=
  lt_trans one_pos (one_lt_log_of_three_le hN)

lemma one_le_blockCount {N : ℝ} (hN : 3 ≤ N) : 1 ≤ blockCount N := by
  unfold blockCount
  have h1 : (1 : ℝ) < Real.log N := one_lt_log_of_three_le hN
  exact Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : Real.log N ≤ 0 := by simpa [h0] using Nat.le_ceil (Real.log N)
    linarith)

lemma blockCount_pos {N : ℝ} (hN : 3 ≤ N) : (0 : ℝ) < (blockCount N : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_blockCount hN))

lemma blockLen_pos {T N : ℝ} (hT : 0 < T) (hN : 3 ≤ N) : 0 < blockLen T N :=
  div_pos hT (blockCount_pos hN)

lemma blockCount_mul_blockLen {T N : ℝ} (hN : 3 ≤ N) :
    (blockCount N : ℝ) * blockLen T N = T := by
  unfold blockLen
  exact mul_div_cancel₀ T (ne_of_gt (blockCount_pos hN))

lemma blockTrunc_measurableSet (T N s : ℝ) (l : ℕ) :
    MeasurableSet (blockTrunc T N s l) :=
  measurableSet_Icc.inter measurableSet_Icc

lemma blockTrunc_subset_Icc (T N s : ℝ) (l : ℕ) :
    blockTrunc T N s l ⊆ Icc 0 s :=
  Set.inter_subset_right

/-- Block weight `w_l(s)` defined in \eqref{eq:w}, with convention `w_0 = 0`. -/
noncomputable def blockWeight {k : ℕ} (TG : TestGroup k) (i j : Fin k)
    (T A₀ : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then 0
  else (A₀ * Real.log TG.N)⁻¹ *
    ((if l = 1 then (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ else 0) +
      (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ l) +
      TG.W_int i j (blockTrunc T TG.N TG.t₁ l))

/-- Total weight `w(s) = ∑_{l=1}^m w_l(s)` defined in \eqref{eq:w}. -/
noncomputable def totalWeight {k : ℕ} (TG : TestGroup k) (i j : Fin k) (T A₀ : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (blockCount TG.N), blockWeight TG i j T A₀ l

lemma blockWeight_zero {k : ℕ} (TG : TestGroup k) (i j : Fin k) (T A₀ : ℝ) :
    blockWeight TG i j T A₀ 0 = 0 := by
  simp [blockWeight]

lemma I_int_nonneg {k : ℕ} (TG : TestGroup k) (i j : Fin k) (J' : Set ℝ) :
    0 ≤ TG.I_int i j J' := by
  unfold TestGroup.I_int
  refine mul_nonneg (inv_nonneg.mpr TG.hN.le) ?_
  exact setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun t =>
    inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2))

/-- Nonnegativity of `W_int` on any measurable subset of `TG.J`. -/
lemma W_int_nonneg' {k : ℕ} (TG : TestGroup k) {i j : Fin k} (hsim : TG.sim i j)
    {J' : Set ℝ} (hJ'_meas : MeasurableSet J') (hJ'_sub : J' ⊆ TG.J) :
    0 ≤ TG.W_int i j J' := by
  unfold TestGroup.W_int
  refine mul_nonneg (inv_nonneg.mpr TG.hN.le) ?_
  refine setIntegral_nonneg hJ'_meas fun t ht => ?_
  have hr : 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2 t (hJ'_sub ht)
  have hq : 0 < TG.qScale i j t := TG.qScale_pos hsim (hJ'_sub ht)
  positivity

lemma blockWeight_nonneg {k : ℕ} (TG : TestGroup k) {i j : Fin k} (hsim : TG.sim i j)
    {T A₀ : ℝ} (hT : 0 < T) (hA₀ : 0 < A₀) (l : ℕ) :
    0 ≤ blockWeight TG i j T A₀ l := by
  unfold blockWeight
  split_ifs with h0 h1
  · exact le_rfl
  · have hL : 0 < Real.log TG.N := log_pos_of_three_le TG.hN3
    have hℓ : 0 < blockLen T TG.N := blockLen_pos hT TG.hN3
    have hr0 : 0 < TG.r i j 0 := TG.hsep i j hsim.1 hsim.2 0 TG.zero_mem_J
    have hq0 : 0 < TG.qScale i j 0 := TG.qScale_pos hsim TG.zero_mem_J
    have hI : 0 ≤ TG.I_int i j (blockTrunc T TG.N TG.t₁ l) := I_int_nonneg TG i j _
    have hW : 0 ≤ TG.W_int i j (blockTrunc T TG.N TG.t₁ l) :=
      W_int_nonneg' TG hsim (blockTrunc_measurableSet _ _ _ _)
        (by rw [GroupSystem.J, TG.ht₀]; exact blockTrunc_subset_Icc _ _ _ _)
    have hN : 0 < TG.N := TG.hN
    positivity
  · have hL : 0 < Real.log TG.N := log_pos_of_three_le TG.hN3
    have hℓ : 0 < blockLen T TG.N := blockLen_pos hT TG.hN3
    have hI : 0 ≤ TG.I_int i j (blockTrunc T TG.N TG.t₁ l) := I_int_nonneg TG i j _
    have hW : 0 ≤ TG.W_int i j (blockTrunc T TG.N TG.t₁ l) :=
      W_int_nonneg' TG hsim (blockTrunc_measurableSet _ _ _ _)
        (by rw [GroupSystem.J, TG.ht₀]; exact blockTrunc_subset_Icc _ _ _ _)
    positivity

lemma totalWeight_nonneg {k : ℕ} (TG : TestGroup k) {i j : Fin k} (hsim : TG.sim i j)
    {T A₀ : ℝ} (hT : 0 < T) (hA₀ : 0 < A₀) :
    0 ≤ totalWeight TG i j T A₀ :=
  Finset.sum_nonneg fun l _ => blockWeight_nonneg TG hsim hT hA₀ l

lemma blockWeight_le_totalWeight {k : ℕ} (TG : TestGroup k) {i j : Fin k} (hsim : TG.sim i j)
    {T A₀ : ℝ} (hT : 0 < T) (hA₀ : 0 < A₀) {l : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ blockCount TG.N) :
    blockWeight TG i j T A₀ l ≤ totalWeight TG i j T A₀ :=
  Finset.single_le_sum (f := fun r => blockWeight TG i j T A₀ r)
    (fun r _ => blockWeight_nonneg TG hsim hT hA₀ r)
    (Finset.mem_Icc.mpr ⟨hl1, hlm⟩)

/-- Decomposition of an integral over `Icc 0 s` into the sum of integrals over the truncated blocks
`blockTrunc T N s l` for `1 ≤ l ≤ blockCount N`, when `0 ≤ s ≤ T`. -/
lemma setIntegral_Icc_eq_sum_blockTrunc {T N s : ℝ} (hT : 0 < T) (hN : 3 ≤ N)
    (hs0 : 0 ≤ s) (hsT : s ≤ T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 s)) :
    ∫ t in Icc 0 s, f t =
      ∑ l ∈ Finset.Icc 1 (blockCount N), ∫ t in blockTrunc T N s l, f t := by
  let m := blockCount N
  let ℓ := blockLen T N
  have hℓ : 0 < ℓ := blockLen_pos hT hN
  let a : ℕ → ℝ := fun r => min s ((r : ℝ) * ℓ)
  have ha0 : a 0 = 0 := by simp [a, hs0]
  have ham : a m = s := by
    simp only [a, m, ℓ, blockCount_mul_blockLen hN]
    exact min_eq_left hsT
  have ha_mono : ∀ r, a r ≤ a (r + 1) := fun r =>
    min_le_min_left s (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hℓ.le)
  have ha_mem : ∀ r, a r ∈ Icc 0 s := fun r =>
    ⟨le_min hs0 (mul_nonneg (Nat.cast_nonneg r) hℓ.le), min_le_left _ _⟩
  have hint_step : ∀ r, IntervalIntegrable f volume (a r) (a (r + 1)) := fun r =>
    (hf.mono (Icc_subset_Icc (ha_mem r).1 (ha_mem (r + 1)).2)).intervalIntegrable_of_Icc (ha_mono r)
  have hsum_adj : ∑ r ∈ Finset.range m, ∫ t in a r..a (r + 1), f t = ∫ t in (0 : ℝ)..s, f t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := a) (f := f) (μ := volume)
      (n := m) (fun r _ => hint_step r)
    rwa [ha0, ham] at h
  have hterm : ∀ r ∈ Finset.range m,
      ∫ t in a r..a (r + 1), f t = ∫ t in blockTrunc T N s (r + 1), f t := by
    intro r _
    by_cases hle : (r : ℝ) * ℓ ≤ s
    · have har : a r = (r : ℝ) * ℓ := min_eq_right hle
      have hset : blockTrunc T N s (r + 1) = Icc (a r) (a (r + 1)) := by
        ext t
        simp only [blockTrunc, blockSet, mem_inter_iff, mem_Icc, Nat.add_sub_cancel, a, har]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩
          exact ⟨h1, le_min h4 h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, h2.trans (min_le_right _ _)⟩,
            ⟨(mul_nonneg (Nat.cast_nonneg r) hℓ.le).trans h1, h2.trans (min_le_left _ _)⟩⟩
      rw [hset, intervalIntegral.integral_of_le (ha_mono r), ← setIntegral_congr_set Ioc_ae_eq_Icc]
    · push Not at hle
      have har : a r = s := min_eq_left hle.le
      have har1 : a (r + 1) = s := min_eq_left (hle.le.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hℓ.le))
      have hempty : blockTrunc T N s (r + 1) = ∅ := by
        ext t
        simp only [blockTrunc, blockSet, mem_inter_iff, mem_Icc, Nat.add_sub_cancel,
          mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩
        linarith
      rw [har, har1, intervalIntegral.integral_same, hempty, setIntegral_empty]
  have hIcc : ∫ t in Icc 0 s, f t = ∫ t in (0 : ℝ)..s, f t := by
    rw [intervalIntegral.integral_of_le hs0, ← setIntegral_congr_set Ioc_ae_eq_Icc]
  rw [hIcc, ← hsum_adj]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_range] at hr
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le r), hr⟩
  · intro r₁ _ r₂ _ h; omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r _; rfl

/-- Pointwise inverse-distance growth controlled by the pair impulse:
for `t₀ ≤ t` in `TG.J`, `r(t)⁻¹ ≤ r(t₀)⁻¹ + 2 C_v N I([t₀, t])`. -/
lemma inv_r_le_of_impulse {k : ℕ} (TG : TestGroup k) {i j : Fin k} (hsim : TG.sim i j)
    {C_v : ℝ} (hv : ∀ l, ∀ u ∈ TG.J, ‖TG.v l u‖ ≤ C_v)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ TG.J) (ht : t ∈ TG.J) (hle : t₀ ≤ t) :
    (TG.r i j t)⁻¹ ≤ (TG.r i j t₀)⁻¹ + 2 * C_v * TG.N * TG.I_int i j (Icc t₀ t) := by
  have hsub : Icc t₀ t ⊆ TG.J := Icc_subset_Icc ht₀.1 ht.2
  let z : ℝ → R3 := fun u => TG.x i u - TG.x j u
  let z' : ℝ → R3 := fun u => TG.v i u - TG.v j u
  have hz_int : ∀ s ∈ Icc t₀ t, z s - z t₀ = ∫ u in t₀..s, z' u := by
    intro s hs
    have hsJ : s ∈ TG.J := hsub hs
    have hi := TG.hx_int i t₀ ht₀ s hsJ
    have hj := TG.hx_int j t₀ ht₀ s hsJ
    have hint_i : IntervalIntegrable (TG.v i) volume t₀ s :=
      ((TG.hv_cont i).mono (Icc_subset_Icc ht₀.1 hsJ.2)).intervalIntegrable_of_Icc hs.1
    have hint_j : IntervalIntegrable (TG.v j) volume t₀ s :=
      ((TG.hv_cont j).mono (Icc_subset_Icc ht₀.1 hsJ.2)).intervalIntegrable_of_Icc hs.1
    have hsub_int := intervalIntegral.integral_sub hint_i hint_j
    calc z s - z t₀ = (TG.x i s - TG.x i t₀) - (TG.x j s - TG.x j t₀) := by simp [z]; abel
      _ = (∫ u in t₀..s, TG.v i u) - (∫ u in t₀..s, TG.v j u) := by rw [hi, hj]
      _ = ∫ u in t₀..s, z' u := hsub_int.symm
  have hz_cont : ContinuousOn z (Icc t₀ t) := ((TG.hx_cont i).sub (TG.hx_cont j)).mono hsub
  have hz'_cont : ContinuousOn z' (Icc t₀ t) :=
    ((TG.hv_cont i).sub (TG.hv_cont j)).mono hsub
  have hz_pos : ∀ u ∈ Icc t₀ t, 0 < ‖z u‖ := fun u hu =>
    TG.hsep i j hsim.1 hsim.2 u (hsub hu)
  have hdiff := inv_norm_sub_of_integral hle hz_cont hz'_cont hz_pos hz_int
  -- Bound `∫ u in t₀..t, -⟪z' u, coulombK (z u)⟫ ≤ ∫ u in t₀..t, 2 C_v / ‖z u‖²`.
  have hr_cont : ContinuousOn (TG.r i j) (Icc t₀ t) :=
    (((TG.hx_cont i).sub (TG.hx_cont j)).norm).mono hsub
  have hK_cont : ContinuousOn (fun u => coulombK (z u)) (Icc t₀ t) := by
    unfold coulombK
    refine ((hr_cont.pow 3).inv₀ fun u hu => pow_ne_zero 3 (ne_of_gt (hz_pos u hu))).smul (M := ℝ) hz_cont
  have hint_lhs : IntervalIntegrable (fun u => -inner ℝ (z' u) (coulombK (z u))) volume t₀ t :=
    ((hz'_cont.inner hK_cont).neg).intervalIntegrable_of_Icc hle
  have hint_rhs : IntervalIntegrable (fun u => 2 * C_v * (TG.r i j u ^ 2)⁻¹) volume t₀ t := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    refine continuousOn_const.mul ((hr_cont.pow 2).inv₀ fun u hu => ?_)
    exact pow_ne_zero 2 (ne_of_gt (hz_pos u hu))
  have hpt : ∀ u ∈ Icc t₀ t,
      -inner ℝ (z' u) (coulombK (z u)) ≤ 2 * C_v * (TG.r i j u ^ 2)⁻¹ := by
    intro u hu
    have hr_pos : 0 < ‖z u‖ := hz_pos u hu
    have hK_norm : ‖coulombK (z u)‖ = (‖z u‖ ^ 2)⁻¹ := by
      unfold coulombK
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hr_pos 3))]
      field_simp [ne_of_gt hr_pos]
    have hcs : -inner ℝ (z' u) (coulombK (z u)) ≤ ‖z' u‖ * (‖z u‖ ^ 2)⁻¹ := by
      have h1 := abs_real_inner_le_norm (z' u) (coulombK (z u))
      rw [hK_norm] at h1
      linarith [neg_le_abs (inner ℝ (z' u) (coulombK (z u)))]
    have hz'_le : ‖z' u‖ ≤ 2 * C_v := by
      calc ‖TG.v i u - TG.v j u‖ ≤ ‖TG.v i u‖ + ‖TG.v j u‖ := norm_sub_le _ _
        _ ≤ C_v + C_v := add_le_add (hv i u (hsub hu)) (hv j u (hsub hu))
        _ = 2 * C_v := by ring
    exact hcs.trans (mul_le_mul_of_nonneg_right hz'_le (by positivity))
  have hint_le := intervalIntegral.integral_mono_on hle hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul] at hint_le
  have hI_eq : TG.N * TG.I_int i j (Icc t₀ t) = ∫ u in t₀..t, (TG.r i j u ^ 2)⁻¹ := by
    unfold TestGroup.I_int
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt TG.hN), one_mul,
      intervalIntegral.integral_of_le hle, ← setIntegral_congr_set Ioc_ae_eq_Icc]
  have hbound : (TG.r i j t)⁻¹ - (TG.r i j t₀)⁻¹ ≤ 2 * C_v * (TG.N * TG.I_int i j (Icc t₀ t)) := by
    rw [hI_eq]
    exact hdiff.le.trans hint_le
  linarith

/-! ### Trace bounds (`eq:trace`) -/

/-- Trace bounds \eqref{eq:trace}: for any test group on `[0, s]` with `s ≤ T ≤ 1` and `0 < A₀ ≤ 1`,
`(r(t)⁻¹)² ≤ C A₀ N L w(s)` for all `t ∈ [0, s]` and `I([0, s]) ≤ C √(A₀ L w(s) / N)`,
with `C` independent of `A₀`, `N`, `T`, `s`. -/
theorem trace_bounds (k_star : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k),
        TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
        ∀ {T A₀ : ℝ}, 0 < T → TG.t₁ ≤ T → 0 < A₀ →
          ∀ {i j : Fin k}, TG.sim i j →
            (∀ t ∈ TG.J, ((TG.r i j t)⁻¹) ^ 2 ≤
              C * A₀ * TG.N * Real.log TG.N * totalWeight TG i j T A₀) ∧
            TG.I_int i j TG.J ≤
              C * Real.sqrt (A₀ * Real.log TG.N * totalWeight TG i j T A₀ / TG.N) := by
  obtain ⟨C12, hC12_pos, hC12⟩ := lemma_1_2 k_star L₀ G C₀ Emax hL₀ hG hC₀ hEmax
  let C : ℝ := max (Real.sqrt C12) (2 + 8 * C12 ^ 3)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro k hk TG hL₀_eq hG_eq hC₀_eq hEmax_eq T A₀ hT hsT hA₀ i j hsim
  obtain ⟨hgm_xv, _, _, _, himp⟩ := hC12 k hk TG hL₀_eq hG_eq hC₀_eq hEmax_eq
  have hL_pos : 0 < Real.log TG.N := log_pos_of_three_le TG.hN3
  have hN_pos : 0 < TG.N := TG.hN
  have hs0 : 0 ≤ TG.t₁ := TG.ht₀ ▸ TG.ht
  have hw_nn : 0 ≤ totalWeight TG i j T A₀ := totalWeight_nonneg TG hsim hT hA₀
  -- Decompose `W(TG.J) = ∑_{l=1}^m W(J_l^s) ≤ A₀ L w(s)`.
  have hW_le : TG.W_int i j TG.J ≤ A₀ * Real.log TG.N * totalWeight TG i j T A₀ := by
    have hr_cont : ContinuousOn (TG.r i j) (Icc 0 TG.t₁) := by
      rw [← TG.ht₀]; exact ((TG.hx_cont i).sub (TG.hx_cont j)).norm
    have hq_cont : ContinuousOn (TG.qScale i j) (Icc 0 TG.t₁) := by
      rw [← TG.ht₀]; exact TG.qScale_continuousOn hsim
    have hf_cont : ContinuousOn
        (fun t => (1 + |Real.log (TG.qScale i j t)|) ^ 2 / (TG.r i j t ^ 3 * TG.qScale i j t))
        (Icc 0 TG.t₁) := by
      refine ContinuousOn.div ?_ ((hr_cont.pow 3).mul hq_cont) ?_
      · refine (continuousOn_const.add ((hq_cont.log fun t ht => ?_).abs)).pow 2
        exact ne_of_gt (TG.qScale_pos hsim (by rwa [GroupSystem.J, TG.ht₀]))
      · intro t ht
        have htJ : t ∈ TG.J := by rwa [GroupSystem.J, TG.ht₀]
        exact ne_of_gt (mul_pos (pow_pos (TG.hsep i j hsim.1 hsim.2 t htJ) 3)
          (TG.qScale_pos hsim htJ))
    have hsum_W : TG.W_int i j TG.J =
        ∑ l ∈ Finset.Icc 1 (blockCount TG.N), TG.W_int i j (blockTrunc T TG.N TG.t₁ l) := by
      unfold TestGroup.W_int GroupSystem.J
      rw [TG.ht₀, setIntegral_Icc_eq_sum_blockTrunc hT TG.hN3 hs0 hsT hf_cont, Finset.mul_sum]
    rw [hsum_W]
    unfold totalWeight
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hl0 : l ≠ 0 := by have := (Finset.mem_Icc.mp hl).1; omega
    unfold blockWeight
    rw [if_neg hl0, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (mul_pos hA₀ hL_pos)), one_mul]
    have hℓ_pos : 0 < blockLen T TG.N := blockLen_pos hT TG.hN3
    have hI_nn : 0 ≤ (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ l) :=
      mul_nonneg (inv_nonneg.mpr hℓ_pos.le) (I_int_nonneg TG i j _)
    have hinit_nn : 0 ≤ (if l = 1 then (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ else 0) := by
      split_ifs
      · have hr0 : 0 < TG.r i j 0 := TG.hsep i j hsim.1 hsim.2 0 TG.zero_mem_J
        have hq0 : 0 < TG.qScale i j 0 := TG.qScale_pos hsim TG.zero_mem_J
        positivity
      · exact le_rfl
    linarith
  -- Second bound: `I(J) ≤ C √(A₀ L w(s) / N)`.
  have hI_sq : (TG.I_int i j TG.J) ^ 2 ≤ C12 * (A₀ * Real.log TG.N * totalWeight TG i j T A₀) / TG.N := by
    have h1 := (himp i j hsim TG.J measurableSet_Icc Subset.rfl).1
    calc (TG.I_int i j TG.J) ^ 2 ≤ C12 * TG.W_int i j TG.J / TG.N := h1
      _ ≤ C12 * (A₀ * Real.log TG.N * totalWeight TG i j T A₀) / TG.N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW_le hC12_pos.le) hN_pos.le
  have hI_bound : TG.I_int i j TG.J ≤
      Real.sqrt C12 * Real.sqrt (A₀ * Real.log TG.N * totalWeight TG i j T A₀ / TG.N) := by
    have h1 : TG.I_int i j TG.J ≤
        Real.sqrt (C12 * (A₀ * Real.log TG.N * totalWeight TG i j T A₀ / TG.N)) := by
      rw [← Real.sqrt_sq (I_int_nonneg TG i j TG.J)]
      refine Real.sqrt_le_sqrt ?_
      have heq : C12 * (A₀ * Real.log TG.N * totalWeight TG i j T A₀) / TG.N =
          C12 * (A₀ * Real.log TG.N * totalWeight TG i j T A₀ / TG.N) := by ring
      linarith
    rwa [Real.sqrt_mul hC12_pos.le] at h1
  refine ⟨?_, ?_⟩
  · intro t ht
    have hv_bound : ∀ l, ∀ u ∈ TG.J, ‖TG.v l u‖ ≤ C12 := fun l u hu =>
      (le_add_of_nonneg_left (norm_nonneg (TG.x l u))).trans (hgm_xv l u hu)
    have ht0_le : (0 : ℝ) ≤ t := TG.ht₀ ▸ ht.1
    have hinv := inv_r_le_of_impulse TG hsim hv_bound TG.zero_mem_J ht ht0_le
    have hI_sub : TG.I_int i j (Icc 0 t) ≤ TG.I_int i j TG.J := by
      unfold TestGroup.I_int
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
      have hc : ContinuousOn (fun u => (TG.r i j u ^ 2)⁻¹) TG.J :=
        (((TG.hx_cont i).sub (TG.hx_cont j)).norm.pow 2).inv₀ fun u hu =>
          pow_ne_zero 2 (ne_of_gt (TG.hsep i j hsim.1 hsim.2 u hu))
      refine setIntegral_mono_set (hc.integrableOn_compact isCompact_Icc) ?_ ?_
      · exact Filter.Eventually.of_forall fun u => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2)
      · exact Eventually.of_forall (by
          intro u hu; exact ⟨TG.ht₀ ▸ hu.1, hu.2.trans ht.2⟩)
    have hinv_le : (TG.r i j t)⁻¹ ≤ (TG.r i j 0)⁻¹ + 2 * C12 * TG.N * TG.I_int i j TG.J := by
      have hmul : 2 * C12 * TG.N * TG.I_int i j (Icc 0 t) ≤ 2 * C12 * TG.N * TG.I_int i j TG.J :=
        mul_le_mul_of_nonneg_left hI_sub (by positivity)
      linarith
    -- Bound `(r(0)⁻¹)² ≤ A₀ N L w(s)`.
    have hr0_sq : ((TG.r i j 0)⁻¹) ^ 2 ≤ A₀ * TG.N * Real.log TG.N * totalWeight TG i j T A₀ := by
      have hr0_pos : 0 < TG.r i j 0 := TG.hsep i j hsim.1 hsim.2 0 TG.zero_mem_J
      have hq0_pos : 0 < TG.qScale i j 0 := TG.qScale_pos hsim TG.zero_mem_J
      have hq0_le1 : TG.qScale i j 0 ^ 2 ≤ 1 := by
        have := TG.qScale_le_one i j 0; nlinarith
      have h1 : ((TG.r i j 0)⁻¹) ^ 2 ≤ TG.N * (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ := by
        rw [inv_pow]
        have hle : TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2 ≤ TG.r i j 0 ^ 2 := by
          nlinarith [sq_nonneg (TG.r i j 0)]
        calc (TG.r i j 0 ^ 2)⁻¹ ≤ (TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ :=
              inv_anti₀ (mul_pos (pow_pos hr0_pos 2) (pow_pos hq0_pos 2)) hle
          _ = TG.N * (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ := by
              field_simp [ne_of_gt hN_pos, ne_of_gt hr0_pos, ne_of_gt hq0_pos]
      have h2 : (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ ≤
          A₀ * Real.log TG.N * blockWeight TG i j T A₀ 1 := by
        unfold blockWeight
        simp only [one_ne_zero, ↓reduceIte]
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (mul_pos hA₀ hL_pos)), one_mul]
        have hℓ_pos : 0 < blockLen T TG.N := blockLen_pos hT TG.hN3
        have hI_nn : 0 ≤ (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ 1) :=
          mul_nonneg (inv_nonneg.mpr hℓ_pos.le) (I_int_nonneg TG i j _)
        have hW_nn : 0 ≤ TG.W_int i j (blockTrunc T TG.N TG.t₁ 1) :=
          W_int_nonneg' TG hsim (blockTrunc_measurableSet _ _ _ _)
            (by rw [GroupSystem.J, TG.ht₀]; exact blockTrunc_subset_Icc _ _ _ _)
        linarith
      have h3 : blockWeight TG i j T A₀ 1 ≤ totalWeight TG i j T A₀ :=
        blockWeight_le_totalWeight TG hsim hT hA₀ le_rfl (one_le_blockCount TG.hN3)
      calc ((TG.r i j 0)⁻¹) ^ 2
          ≤ TG.N * (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ := h1
        _ ≤ TG.N * (A₀ * Real.log TG.N * blockWeight TG i j T A₀ 1) :=
            mul_le_mul_of_nonneg_left h2 hN_pos.le
        _ ≤ TG.N * (A₀ * Real.log TG.N * totalWeight TG i j T A₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hN_pos.le
        _ = A₀ * TG.N * Real.log TG.N * totalWeight TG i j T A₀ := by ring
    -- Combine via `(a + b)² ≤ 2a² + 2b²`.
    have hsq_le : ((TG.r i j t)⁻¹) ^ 2 ≤
        2 * ((TG.r i j 0)⁻¹) ^ 2 + 2 * (2 * C12 * TG.N * TG.I_int i j TG.J) ^ 2 := by
      have h0 : 0 ≤ (TG.r i j t)⁻¹ := inv_nonneg.mpr (TG.hsep i j hsim.1 hsim.2 t ht).le
      have h1 := pow_le_pow_left₀ h0 hinv_le 2
      nlinarith [sq_nonneg ((TG.r i j 0)⁻¹ - 2 * C12 * TG.N * TG.I_int i j TG.J)]
    have hterm2 : (2 * C12 * TG.N * TG.I_int i j TG.J) ^ 2 ≤
        4 * C12 ^ 3 * (A₀ * TG.N * Real.log TG.N * totalWeight TG i j T A₀) := by
      have h1 : (2 * C12 * TG.N * TG.I_int i j TG.J) ^ 2 =
          4 * C12 ^ 2 * TG.N ^ 2 * (TG.I_int i j TG.J) ^ 2 := by ring
      rw [h1]
      calc 4 * C12 ^ 2 * TG.N ^ 2 * (TG.I_int i j TG.J) ^ 2
          ≤ 4 * C12 ^ 2 * TG.N ^ 2 * (C12 * (A₀ * Real.log TG.N * totalWeight TG i j T A₀) / TG.N) :=
            mul_le_mul_of_nonneg_left hI_sq (by positivity)
        _ = 4 * C12 ^ 3 * (A₀ * TG.N * Real.log TG.N * totalWeight TG i j T A₀) := by
            field_simp [ne_of_gt hN_pos]
    have hC_ge : 2 + 8 * C12 ^ 3 ≤ C := le_max_right _ _
    calc ((TG.r i j t)⁻¹) ^ 2
        ≤ (2 + 8 * C12 ^ 3) * (A₀ * TG.N * Real.log TG.N * totalWeight TG i j T A₀) := by linarith
      _ ≤ C * (A₀ * TG.N * Real.log TG.N * totalWeight TG i j T A₀) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = C * A₀ * TG.N * Real.log TG.N * totalWeight TG i j T A₀ := by ring
  · have hC_ge : Real.sqrt C12 ≤ C := le_max_left _ _
    exact hI_bound.trans (mul_le_mul_of_nonneg_right hC_ge (Real.sqrt_nonneg _))

/-! ### Step 1 of Lemma 1.3: Pointwise secant matrix identity -/

/-- Secant kernel `k(t) = C_k / (N r r') * (r⁻¹ + r'⁻¹)`. -/
noncomputable def secantKernel (C_k N r r' : ℝ) : ℝ :=
  C_k / (N * r * r') * (r⁻¹ + r'⁻¹)

/-- The continuous secant matrix `A(y, ỹ) : R3 →L[ℝ] R3` from Step 1 of Lemma 1.3. -/
noncomputable def secantMat (N : ℝ) (y y' : R3) : R3 →L[ℝ] R3 :=
  let r : ℝ := ‖y‖
  let r' : ℝ := ‖y'‖
  let n : R3 := r⁻¹ • y
  let n' : R3 := r'⁻¹ • y'
  let d : R3 := (r + r')⁻¹ • (y + y')
  let v : R3 := (r + r')⁻¹ • (n + n') + r⁻¹ • n + r'⁻¹ • n'
  (N * r * r')⁻¹ • ((2 / (r + r')) • ContinuousLinearMap.id ℝ R3 - (innerSL ℝ d).smulRight v)

lemma secant_d_inner_sub {y y' : R3} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    inner ℝ (((‖y‖ + ‖y'‖)⁻¹ : ℝ) • (y + y')) (y - y') = ‖y‖ - ‖y'‖ := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hr' : 0 < ‖y'‖ := norm_pos_iff.mpr hy'
  have hsum_ne : ‖y‖ + ‖y'‖ ≠ 0 := ne_of_gt (add_pos hr hr')
  rw [inner_smul_left]
  simp only [conj_trivial, inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm y' y]
  field_simp [hsum_ne]
  ring

/-- Pointwise secant matrix identity: `N⁻¹ • (K(y) - K(ỹ)) = A(y, ỹ) (y - ỹ)`. -/
lemma coulombK_sub_eq_secantMat {N : ℝ} (hN : N ≠ 0) {y y' : R3} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    N⁻¹ • (coulombK y - coulombK y') = secantMat N y y' (y - y') := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hr' : 0 < ‖y'‖ := norm_pos_iff.mpr hy'
  let r : ℝ := ‖y‖
  let r' : ℝ := ‖y'‖
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hr'_ne : r' ≠ 0 := ne_of_gt hr'
  have hsum_ne : r + r' ≠ 0 := ne_of_gt (add_pos hr hr')
  let n : R3 := r⁻¹ • y
  let n' : R3 := r'⁻¹ • y'
  have hy_eq : y = r • n := by simp [n, r, smul_smul, mul_inv_cancel₀ hr_ne]
  have hy'_eq : y' = r' • n' := by simp [n', r', smul_smul, mul_inv_cancel₀ hr'_ne]
  have hKy : coulombK y = (r ^ 2)⁻¹ • n := by
    unfold coulombK
    simp only [n, r, smul_smul]
    congr 1; field_simp [hr_ne]
  have hKy' : coulombK y' = (r' ^ 2)⁻¹ • n' := by
    unfold coulombK
    simp only [n', r', smul_smul]
    congr 1; field_simp [hr'_ne]
  have hd_inner : inner ℝ ((r + r')⁻¹ • (y + y')) (y - y') = r - r' :=
    secant_d_inner_sub hy hy'
  -- Expand `secantMat N y y' (y - y')` in the basis `{n, n'}` and compare scalar coefficients.
  change N⁻¹ • (coulombK y - coulombK y') =
    (N * r * r')⁻¹ • ((2 / (r + r')) • (y - y') -
      inner ℝ ((r + r')⁻¹ • (y + y')) (y - y') • ((r + r')⁻¹ • (n + n') + r⁻¹ • n + r'⁻¹ • n'))
  rw [hd_inner, hKy, hKy', hy_eq, hy'_eq]
  simp only [smul_sub, smul_add, smul_smul]
  -- Collect coefficients of `n` and `n'`.
  have hcoeff_n :
      N⁻¹ * (r ^ 2)⁻¹ =
      (N * r * r')⁻¹ * (2 / (r + r') * r) -
        ((N * r * r')⁻¹ * ((r - r') * (r + r')⁻¹) + (N * r * r')⁻¹ * ((r - r') * r⁻¹)) := by
    field_simp [hN, hr_ne, hr'_ne, hsum_ne]; ring
  have hcoeff_n' :
      -(N⁻¹ * (r' ^ 2)⁻¹) =
      -((N * r * r')⁻¹ * (2 / (r + r') * r')) -
        ((N * r * r')⁻¹ * ((r - r') * (r + r')⁻¹) + (N * r * r')⁻¹ * ((r - r') * r'⁻¹)) := by
    field_simp [hN, hr_ne, hr'_ne, hsum_ne]; ring
  rw [show (N⁻¹ * (r ^ 2)⁻¹) • n - (N⁻¹ * (r' ^ 2)⁻¹) • n' =
      (N⁻¹ * (r ^ 2)⁻¹) • n + (-(N⁻¹ * (r' ^ 2)⁻¹)) • n' by rw [neg_smul, sub_eq_add_neg]]
  rw [hcoeff_n, hcoeff_n']
  simp only [sub_smul, add_smul, neg_smul]
  abel

/-- Symmetry of `secantMat` under swapping `y` and `ỹ`. -/
lemma secantMat_swap (N : ℝ) (y y' : R3) : secantMat N y' y = secantMat N y y' := by
  apply ContinuousLinearMap.ext
  intro z
  change (N * ‖y'‖ * ‖y‖)⁻¹ • ((2 / (‖y'‖ + ‖y‖)) • z -
      inner ℝ ((‖y'‖ + ‖y‖)⁻¹ • (y' + y)) z •
        ((‖y'‖ + ‖y‖)⁻¹ • (‖y'‖⁻¹ • y' + ‖y‖⁻¹ • y) + ‖y'‖⁻¹ • (‖y'‖⁻¹ • y') + ‖y‖⁻¹ • (‖y‖⁻¹ • y))) =
    (N * ‖y‖ * ‖y'‖)⁻¹ • ((2 / (‖y‖ + ‖y'‖)) • z -
      inner ℝ ((‖y‖ + ‖y'‖)⁻¹ • (y + y')) z •
        ((‖y‖ + ‖y'‖)⁻¹ • (‖y‖⁻¹ • y + ‖y'‖⁻¹ • y') + ‖y‖⁻¹ • (‖y‖⁻¹ • y) + ‖y'‖⁻¹ • (‖y'‖⁻¹ • y')))
  have h1 : N * ‖y'‖ * ‖y‖ = N * ‖y‖ * ‖y'‖ := by ring
  have h2 : ‖y'‖ + ‖y‖ = ‖y‖ + ‖y'‖ := add_comm _ _
  have h3 : y' + y = y + y' := add_comm _ _
  have h4 : (‖y'‖⁻¹ • y' + ‖y‖⁻¹ • y) = (‖y‖⁻¹ • y + ‖y'‖⁻¹ • y') := add_comm _ _
  have h5 : (‖y'‖ + ‖y‖)⁻¹ • (‖y'‖⁻¹ • y' + ‖y‖⁻¹ • y) + ‖y'‖⁻¹ • (‖y'‖⁻¹ • y') + ‖y‖⁻¹ • (‖y‖⁻¹ • y) =
      (‖y‖ + ‖y'‖)⁻¹ • (‖y‖⁻¹ • y + ‖y'‖⁻¹ • y') + ‖y‖⁻¹ • (‖y‖⁻¹ • y) + ‖y'‖⁻¹ • (‖y'‖⁻¹ • y') := by
    rw [h2, h4]; abel
  rw [h5, h1, h2, h3]

/-- Symmetry of `secantMat` under simultaneous sign reversal `(y, ỹ) ↦ (-y, -ỹ)`. -/
lemma secantMat_neg (N : ℝ) (y y' : R3) : secantMat N (-y) (-y') = secantMat N y y' := by
  apply ContinuousLinearMap.ext
  intro z
  change (N * ‖-y‖ * ‖-y'‖)⁻¹ • ((2 / (‖-y‖ + ‖-y'‖)) • z -
      inner ℝ ((‖-y‖ + ‖-y'‖)⁻¹ • (-y + -y')) z •
        ((‖-y‖ + ‖-y'‖)⁻¹ • (‖-y‖⁻¹ • (-y) + ‖-y'‖⁻¹ • (-y')) + ‖-y‖⁻¹ • (‖-y‖⁻¹ • (-y)) +
          ‖-y'‖⁻¹ • (‖-y'‖⁻¹ • (-y')))) =
    (N * ‖y‖ * ‖y'‖)⁻¹ • ((2 / (‖y‖ + ‖y'‖)) • z -
      inner ℝ ((‖y‖ + ‖y'‖)⁻¹ • (y + y')) z •
        ((‖y‖ + ‖y'‖)⁻¹ • (‖y‖⁻¹ • y + ‖y'‖⁻¹ • y') + ‖y‖⁻¹ • (‖y‖⁻¹ • y) + ‖y'‖⁻¹ • (‖y'‖⁻¹ • y')))
  simp only [norm_neg, smul_neg]
  have hd : (‖y‖ + ‖y'‖)⁻¹ • (-y + -y') = -((‖y‖ + ‖y'‖)⁻¹ • (y + y')) := by
    rw [← neg_add, smul_neg]
  have hv : (‖y‖ + ‖y'‖)⁻¹ • (-(‖y‖⁻¹ • y) + -(‖y'‖⁻¹ • y')) + -(‖y‖⁻¹ • (‖y‖⁻¹ • y)) +
      -(‖y'‖⁻¹ • (‖y'‖⁻¹ • y')) =
      -((‖y‖ + ‖y'‖)⁻¹ • (‖y‖⁻¹ • y + ‖y'‖⁻¹ • y') + ‖y‖⁻¹ • (‖y‖⁻¹ • y) + ‖y'‖⁻¹ • (‖y'‖⁻¹ • y')) := by
    rw [← neg_add, smul_neg]; abel
  rw [hd, hv, inner_neg_left, neg_smul, smul_neg, neg_neg]

/-- Operator-norm bound for `secantMat`: `‖A(y, ỹ) z‖ ≤ secantKernel 2 N ‖y‖ ‖ỹ‖ * ‖z‖`. -/
lemma norm_secantMat_apply_le {N : ℝ} (hN : 0 < N) {y y' : R3} (hy : y ≠ 0) (hy' : y' ≠ 0)
    (z : R3) :
    ‖secantMat N y y' z‖ ≤ secantKernel 2 N ‖y‖ ‖y'‖ * ‖z‖ := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hr' : 0 < ‖y'‖ := norm_pos_iff.mpr hy'
  let r := ‖y‖
  let r' := ‖y'‖
  let n : R3 := r⁻¹ • y
  let n' : R3 := r'⁻¹ • y'
  let d : R3 := (r + r')⁻¹ • (y + y')
  let v : R3 := (r + r')⁻¹ • (n + n') + r⁻¹ • n + r'⁻¹ • n'
  have hn : ‖n‖ = 1 := by
    simp [n, r, norm_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ (ne_of_gt hr)]
  have hn' : ‖n'‖ = 1 := by
    simp [n', r', norm_smul, abs_of_pos (inv_pos.mpr hr'), inv_mul_cancel₀ (ne_of_gt hr')]
  have hd : ‖d‖ ≤ 1 := by
    change ‖(r + r')⁻¹ • (y + y')‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (add_pos hr hr'))]
    calc (r + r')⁻¹ * ‖y + y'‖ ≤ (r + r')⁻¹ * (r + r') :=
          mul_le_mul_of_nonneg_left (norm_add_le y y') (by positivity)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt (add_pos hr hr'))
  have hv : ‖v‖ ≤ 2 / (r + r') + r⁻¹ + r'⁻¹ := by
    have h1 : ‖(r + r')⁻¹ • (n + n')‖ ≤ 2 / (r + r') := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (add_pos hr hr'))]
      calc (r + r')⁻¹ * ‖n + n'‖ ≤ (r + r')⁻¹ * (‖n‖ + ‖n'‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le n n') (by positivity)
        _ = 2 / (r + r') := by rw [hn, hn']; ring
    have h2 : ‖r⁻¹ • n‖ = r⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hn, mul_one]
    have h3 : ‖r'⁻¹ • n'‖ = r'⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr'), hn', mul_one]
    calc ‖v‖ ≤ ‖(r + r')⁻¹ • (n + n') + r⁻¹ • n‖ + ‖r'⁻¹ • n'‖ := norm_add_le _ _
      _ ≤ (‖(r + r')⁻¹ • (n + n')‖ + ‖r⁻¹ • n‖) + ‖r'⁻¹ • n'‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 2 / (r + r') + r⁻¹ + r'⁻¹ := by linarith
  have h4 : 4 / (r + r') ≤ r⁻¹ + r'⁻¹ := by
    have hsq : 4 * (r * r') ≤ (r + r') ^ 2 := by nlinarith [sq_nonneg (r - r')]
    have h1 : 4 / (r + r') ≤ (r + r') / (r * r') := by
      rw [div_le_div_iff₀ (add_pos hr hr') (mul_pos hr hr')]
      linarith
    have h2 : (r + r') / (r * r') = r⁻¹ + r'⁻¹ := by
      have hr_ne : r ≠ 0 := ne_of_gt hr
      have hr'_ne : r' ≠ 0 := ne_of_gt hr'
      field_simp [hr_ne, hr'_ne]; ring
    linarith
  have hinner : |inner ℝ d z| ≤ ‖z‖ := by
    calc |inner ℝ d z| ≤ ‖d‖ * ‖z‖ := abs_real_inner_le_norm d z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  change ‖(N * r * r')⁻¹ • ((2 / (r + r')) • z - inner ℝ d z • v)‖ ≤
    secantKernel 2 N r r' * ‖z‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos (mul_pos hN hr) hr'))]
  have hbody : ‖(2 / (r + r')) • z - inner ℝ d z • v‖ ≤ (2 * (r⁻¹ + r'⁻¹)) * ‖z‖ := by
    calc ‖(2 / (r + r')) • z - inner ℝ d z • v‖
        ≤ ‖(2 / (r + r')) • z‖ + ‖inner ℝ d z • v‖ := norm_sub_le _ _
      _ = (2 / (r + r')) * ‖z‖ + |inner ℝ d z| * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (div_pos (by norm_num) (add_pos hr hr'))]
      _ ≤ (2 / (r + r')) * ‖z‖ + ‖z‖ * (2 / (r + r') + r⁻¹ + r'⁻¹) := by
          gcongr
      _ = (4 / (r + r') + r⁻¹ + r'⁻¹) * ‖z‖ := by ring
      _ ≤ (2 * (r⁻¹ + r'⁻¹)) * ‖z‖ := by
          refine mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
  calc (N * r * r')⁻¹ * ‖(2 / (r + r')) • z - inner ℝ d z • v‖
      ≤ (N * r * r')⁻¹ * ((2 * (r⁻¹ + r'⁻¹)) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hbody (by positivity)
    _ = secantKernel 2 N r r' * ‖z‖ := by
        unfold secantKernel; ring

/-- Pointwise secant bound: `‖N⁻¹ • (K(y) - K(ỹ))‖ ≤ secantKernel 2 N ‖y‖ ‖ỹ‖ * ‖y - ỹ‖`. -/
theorem norm_coulombK_sub_le {N : ℝ} (hN : 0 < N) {y y' : R3} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    ‖N⁻¹ • (coulombK y - coulombK y')‖ ≤ secantKernel 2 N ‖y‖ ‖y'‖ * ‖y - y'‖ := by
  rw [coulombK_sub_eq_secantMat (ne_of_gt hN) hy hy']
  exact norm_secantMat_apply_le hN hy hy' (y - y')

/-! ### Step 2 of Lemma 1.3: Blockwise integral bound (`eq:secant`) -/

/-- Auxiliary single-pair blockwise bounds used in Step 2 of Lemma 1.3:
on any nonempty truncated block `J_l^s` (`1 ≤ l ≤ m`),
`r(t)⁻¹ ≤ C_sup √(A₀ N L (w_{l-1} + w_l))` and `I(J_l^s) ≤ √C12 √(A₀ L w_l / N)`. -/
private lemma block_sup_inv_r_and_I_bound {k : ℕ} (TG : TestGroup k)
    {i j : Fin k} (hsim : TG.sim i j)
    {C12 T A₀ : ℝ} (hC12_pos : 0 < C12) (hT : 0 < T) (hA₀ : 0 < A₀)
    (hv_bound : ∀ l, ∀ u ∈ TG.J, ‖TG.v l u‖ ≤ C12)
    (himp : ∀ J' : Set ℝ, MeasurableSet J' → J' ⊆ TG.J →
      (TG.I_int i j J') ^ 2 ≤ C12 * TG.W_int i j J' / TG.N)
    {l : ℕ} (hl1 : 1 ≤ l) :
    (∀ t ∈ blockTrunc T TG.N TG.t₁ l,
      (TG.r i j t)⁻¹ ≤ (1 + 2 * C12 * Real.sqrt (2 * C12)) *
        Real.sqrt (A₀ * TG.N * Real.log TG.N *
          (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l))) ∧
    TG.I_int i j (blockTrunc T TG.N TG.t₁ l) ≤
      Real.sqrt C12 * Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ l / TG.N) := by
  have hL_pos : 0 < Real.log TG.N := log_pos_of_three_le TG.hN3
  have hN_pos : 0 < TG.N := TG.hN
  have hℓ_pos : 0 < blockLen T TG.N := blockLen_pos hT TG.hN3
  have hW_le : ∀ r : ℕ, 1 ≤ r →
      TG.W_int i j (blockTrunc T TG.N TG.t₁ r) ≤ A₀ * Real.log TG.N * blockWeight TG i j T A₀ r := by
    intro r hr1
    have hr0 : r ≠ 0 := by omega
    unfold blockWeight
    rw [if_neg hr0, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (mul_pos hA₀ hL_pos)), one_mul]
    have hI_nn : 0 ≤ (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ r) :=
      mul_nonneg (inv_nonneg.mpr hℓ_pos.le) (I_int_nonneg TG i j _)
    have hinit_nn : 0 ≤ (if r = 1 then (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ else 0) := by
      split_ifs
      · have hr0' : 0 < TG.r i j 0 := TG.hsep i j hsim.1 hsim.2 0 TG.zero_mem_J
        have hq0 : 0 < TG.qScale i j 0 := TG.qScale_pos hsim TG.zero_mem_J
        positivity
      · exact le_rfl
    linarith
  have hI_block : ∀ r : ℕ, 1 ≤ r →
      TG.I_int i j (blockTrunc T TG.N TG.t₁ r) ≤
        Real.sqrt C12 * Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ r / TG.N) := by
    intro r hr1
    have hsub : blockTrunc T TG.N TG.t₁ r ⊆ TG.J := by
      rw [GroupSystem.J, TG.ht₀]; exact blockTrunc_subset_Icc _ _ _ _
    have hsq := himp _ (blockTrunc_measurableSet _ _ _ _) hsub
    have h1 : (TG.I_int i j (blockTrunc T TG.N TG.t₁ r)) ^ 2 ≤
        C12 * (A₀ * Real.log TG.N * blockWeight TG i j T A₀ r / TG.N) := by
      calc (TG.I_int i j (blockTrunc T TG.N TG.t₁ r)) ^ 2
          ≤ C12 * TG.W_int i j (blockTrunc T TG.N TG.t₁ r) / TG.N := hsq
        _ ≤ C12 * (A₀ * Real.log TG.N * blockWeight TG i j T A₀ r) / TG.N :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hW_le r hr1) hC12_pos.le) hN_pos.le
        _ = C12 * (A₀ * Real.log TG.N * blockWeight TG i j T A₀ r / TG.N) := by ring
    have h2 : TG.I_int i j (blockTrunc T TG.N TG.t₁ r) ≤
        Real.sqrt (C12 * (A₀ * Real.log TG.N * blockWeight TG i j T A₀ r / TG.N)) := by
      rw [← Real.sqrt_sq (I_int_nonneg TG i j _)]
      exact Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul hC12_pos.le] at h2
  refine ⟨?_, hI_block l hl1⟩
  intro t ht
  have htJ : t ∈ TG.J := by rw [GroupSystem.J, TG.ht₀]; exact ht.2
  have hw_prev_nn : 0 ≤ blockWeight TG i j T A₀ (l - 1) := blockWeight_nonneg TG hsim hT hA₀ (l - 1)
  have hw_curr_nn : 0 ≤ blockWeight TG i j T A₀ l := blockWeight_nonneg TG hsim hT hA₀ l
  have hr2_cont : ContinuousOn (fun u => (TG.r i j u ^ 2)⁻¹) TG.J :=
    (((TG.hx_cont i).sub (TG.hx_cont j)).norm.pow 2).inv₀ fun u hu =>
      pow_ne_zero 2 (ne_of_gt (TG.hsep i j hsim.1 hsim.2 u hu))
  have hr2_int : IntegrableOn (fun u => (TG.r i j u ^ 2)⁻¹) TG.J volume :=
    hr2_cont.integrableOn_compact isCompact_Icc
  by_cases hl_eq1 : l = 1
  · subst hl_eq1
    have ht0 : (0 : ℝ) ≤ t := ht.2.1
    have hinv := inv_r_le_of_impulse TG hsim hv_bound TG.zero_mem_J htJ ht0
    have hsub : Icc 0 t ⊆ blockTrunc T TG.N TG.t₁ 1 := by
      intro u hu
      exact ⟨⟨by simpa using hu.1, hu.2.trans ht.1.2⟩, ⟨hu.1, hu.2.trans ht.2.2⟩⟩
    have hI_sub : TG.I_int i j (Icc 0 t) ≤ TG.I_int i j (blockTrunc T TG.N TG.t₁ 1) := by
      unfold TestGroup.I_int
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
      refine setIntegral_mono_set (hr2_int.mono_set (by rw [GroupSystem.J, TG.ht₀]; exact blockTrunc_subset_Icc _ _ _ _))
        (Eventually.of_forall fun u => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2))
        (Eventually.of_forall hsub)
    -- Bound `(r(0))⁻¹ ≤ √(A₀ N L w_1)`.
    have hr0_le : (TG.r i j 0)⁻¹ ≤
        Real.sqrt (A₀ * TG.N * Real.log TG.N * (blockWeight TG i j T A₀ 0 + blockWeight TG i j T A₀ 1)) := by
      rw [blockWeight_zero, zero_add]
      have hr0_pos : 0 < TG.r i j 0 := TG.hsep i j hsim.1 hsim.2 0 TG.zero_mem_J
      have hq0_pos : 0 < TG.qScale i j 0 := TG.qScale_pos hsim TG.zero_mem_J
      have hq0_le1 : TG.qScale i j 0 ^ 2 ≤ 1 := by have := TG.qScale_le_one i j 0; nlinarith
      have hsq : ((TG.r i j 0)⁻¹) ^ 2 ≤ A₀ * TG.N * Real.log TG.N * blockWeight TG i j T A₀ 1 := by
        have h1 : ((TG.r i j 0)⁻¹) ^ 2 ≤ TG.N * (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ := by
          rw [inv_pow]
          have hle : TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2 ≤ TG.r i j 0 ^ 2 := by
            nlinarith [sq_nonneg (TG.r i j 0)]
          calc (TG.r i j 0 ^ 2)⁻¹ ≤ (TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ :=
                inv_anti₀ (mul_pos (pow_pos hr0_pos 2) (pow_pos hq0_pos 2)) hle
            _ = TG.N * (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ := by
                field_simp [ne_of_gt hN_pos, ne_of_gt hr0_pos, ne_of_gt hq0_pos]
        have h2 : (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ ≤
            A₀ * Real.log TG.N * blockWeight TG i j T A₀ 1 := by
          unfold blockWeight
          simp only [one_ne_zero, ↓reduceIte]
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (mul_pos hA₀ hL_pos)), one_mul]
          have hI_nn : 0 ≤ (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ 1) :=
            mul_nonneg (inv_nonneg.mpr hℓ_pos.le) (I_int_nonneg TG i j _)
          have hW_nn : 0 ≤ TG.W_int i j (blockTrunc T TG.N TG.t₁ 1) :=
            W_int_nonneg' TG hsim (blockTrunc_measurableSet _ _ _ _)
              (by rw [GroupSystem.J, TG.ht₀]; exact blockTrunc_subset_Icc _ _ _ _)
          linarith
        calc ((TG.r i j 0)⁻¹) ^ 2
            ≤ TG.N * (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ := h1
          _ ≤ TG.N * (A₀ * Real.log TG.N * blockWeight TG i j T A₀ 1) :=
              mul_le_mul_of_nonneg_left h2 hN_pos.le
          _ = A₀ * TG.N * Real.log TG.N * blockWeight TG i j T A₀ 1 := by ring
      rw [← Real.sqrt_sq (inv_nonneg.mpr hr0_pos.le)]
      exact Real.sqrt_le_sqrt hsq
    have hI_term : 2 * C12 * TG.N * TG.I_int i j (Icc 0 t) ≤
        2 * C12 * Real.sqrt (2 * C12) *
          Real.sqrt (A₀ * TG.N * Real.log TG.N * (blockWeight TG i j T A₀ 0 + blockWeight TG i j T A₀ 1)) := by
      rw [blockWeight_zero, zero_add]
      have h1 := hI_sub.trans (hI_block 1 le_rfl)
      have hsqrt_eq : TG.N * Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ 1 / TG.N) =
          Real.sqrt (A₀ * TG.N * Real.log TG.N * blockWeight TG i j T A₀ 1) := by
        calc TG.N * Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ 1 / TG.N)
            = Real.sqrt (TG.N ^ 2) * Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ 1 / TG.N) := by
              rw [Real.sqrt_sq hN_pos.le]
          _ = Real.sqrt (TG.N ^ 2 * (A₀ * Real.log TG.N * blockWeight TG i j T A₀ 1 / TG.N)) :=
              (Real.sqrt_mul (sq_nonneg TG.N) _).symm
          _ = Real.sqrt (A₀ * TG.N * Real.log TG.N * blockWeight TG i j T A₀ 1) := by
              congr 1; field_simp [ne_of_gt hN_pos]
      have hle2 : Real.sqrt C12 ≤ Real.sqrt (2 * C12) := Real.sqrt_le_sqrt (by linarith)
      calc 2 * C12 * TG.N * TG.I_int i j (Icc 0 t)
          ≤ 2 * C12 * TG.N * (Real.sqrt C12 * Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ 1 / TG.N)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * C12 * Real.sqrt C12 * (TG.N * Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ 1 / TG.N)) := by ring
        _ = 2 * C12 * Real.sqrt C12 * Real.sqrt (A₀ * TG.N * Real.log TG.N * blockWeight TG i j T A₀ 1) := by rw [hsqrt_eq]
        _ ≤ 2 * C12 * Real.sqrt (2 * C12) * Real.sqrt (A₀ * TG.N * Real.log TG.N * blockWeight TG i j T A₀ 1) := by
            gcongr
    linarith
  · -- Case `l ≥ 2`: pick `t₀ ∈ J_{l-1}` minimizing `(r u ^ 2)⁻¹`.
    have hl2 : 2 ≤ l := by omega
    have hprev_le_s : ((l - 1 : ℕ) : ℝ) * blockLen T TG.N ≤ TG.t₁ :=
      ht.1.1.trans ht.2.2
    have hprev_sub_J : blockSet T TG.N (l - 1) ⊆ TG.J := by
      intro u hu
      rw [GroupSystem.J, TG.ht₀]
      exact ⟨(mul_nonneg (Nat.cast_nonneg _) hℓ_pos.le).trans hu.1, hu.2.trans hprev_le_s⟩
    have hprev_eq : blockTrunc T TG.N TG.t₁ (l - 1) = blockSet T TG.N (l - 1) := by
      refine Set.inter_eq_left.mpr ?_
      have := hprev_sub_J; rwa [GroupSystem.J, TG.ht₀] at this
    have hprev_le : (((l - 1 - 1 : ℕ) : ℝ) * blockLen T TG.N) ≤ ((l - 1 : ℕ) : ℝ) * blockLen T TG.N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (l - 1) 1) hℓ_pos.le
    have hprev_ne : (blockSet T TG.N (l - 1)).Nonempty :=
      ⟨((l - 1 : ℕ) : ℝ) * blockLen T TG.N, hprev_le, le_rfl⟩
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn hprev_ne (hr2_cont.mono hprev_sub_J)
    have ht₀J : t₀ ∈ TG.J := hprev_sub_J ht₀_mem
    have ht₀_le_t : t₀ ≤ t := ht₀_mem.2.trans ht.1.1
    -- Averaging on `J_{l-1}` gives `(r t₀ ^ 2)⁻¹ ≤ N ℓ⁻¹ I(J_{l-1}^s) ≤ A₀ N L w_{l-1}`.
    have hr0_sq : ((TG.r i j t₀)⁻¹) ^ 2 ≤
        A₀ * TG.N * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) := by
      have hlen_prev : ((l - 1 : ℕ) : ℝ) * blockLen T TG.N -
          (((l - 1 - 1 : ℕ) : ℝ) * blockLen T TG.N) = blockLen T TG.N := by
        have hnat : ((l - 1 : ℕ) : ℝ) = ((l - 1 - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ l - 1)).symm
        rw [hnat]; ring
      have hmin_int : blockLen T TG.N * (TG.r i j t₀ ^ 2)⁻¹ ≤
          ∫ u in blockSet T TG.N (l - 1), (TG.r i j u ^ 2)⁻¹ := by
        have h1 : ∫ u in blockSet T TG.N (l - 1), (TG.r i j t₀ ^ 2)⁻¹ ≤
            ∫ u in blockSet T TG.N (l - 1), (TG.r i j u ^ 2)⁻¹ :=
          setIntegral_mono_on (integrableOn_const (by simp [blockSet]))
            (hr2_int.mono_set hprev_sub_J) measurableSet_Icc (fun u hu => ht₀_min hu)
        rw [setIntegral_const, smul_eq_mul, Measure.real, blockSet, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hprev_le), hlen_prev] at h1
        exact h1
      have hI_prev_ge : (TG.r i j t₀ ^ 2)⁻¹ ≤
          TG.N * ((blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ (l - 1))) := by
        unfold TestGroup.I_int
        rw [hprev_eq]
        have hcalc : TG.N * ((blockLen T TG.N)⁻¹ * (TG.N⁻¹ * ∫ u in blockSet T TG.N (l - 1), (TG.r i j u ^ 2)⁻¹)) =
            (blockLen T TG.N)⁻¹ * ∫ u in blockSet T TG.N (l - 1), (TG.r i j u ^ 2)⁻¹ := by
          field_simp [ne_of_gt hN_pos, ne_of_gt hℓ_pos]
        rw [hcalc]
        have hmul := mul_le_mul_of_nonneg_left hmin_int (inv_nonneg.mpr hℓ_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hℓ_pos), one_mul] at hmul
      have hw_prev_ge : (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ (l - 1)) ≤
          A₀ * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) := by
        have hne0 : l - 1 ≠ 0 := by omega
        unfold blockWeight
        rw [if_neg hne0, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (mul_pos hA₀ hL_pos)), one_mul]
        have hW_nn : 0 ≤ TG.W_int i j (blockTrunc T TG.N TG.t₁ (l - 1)) :=
          W_int_nonneg' TG hsim (blockTrunc_measurableSet _ _ _ _)
            (by rw [GroupSystem.J, TG.ht₀]; exact blockTrunc_subset_Icc _ _ _ _)
        have hinit_nn : 0 ≤ (if l - 1 = 1 then (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ else 0) := by
          split_ifs
          · have hr0' : 0 < TG.r i j 0 := TG.hsep i j hsim.1 hsim.2 0 TG.zero_mem_J
            have hq0 : 0 < TG.qScale i j 0 := TG.qScale_pos hsim TG.zero_mem_J
            positivity
          · exact le_rfl
        linarith
      rw [inv_pow]
      calc (TG.r i j t₀ ^ 2)⁻¹
          ≤ TG.N * ((blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ (l - 1))) := hI_prev_ge
        _ ≤ TG.N * (A₀ * Real.log TG.N * blockWeight TG i j T A₀ (l - 1)) :=
            mul_le_mul_of_nonneg_left hw_prev_ge hN_pos.le
        _ = A₀ * TG.N * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) := by ring
    have hr0_le : (TG.r i j t₀)⁻¹ ≤
        Real.sqrt (A₀ * TG.N * Real.log TG.N * (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l)) := by
      have hr0_pos : 0 < TG.r i j t₀ := TG.hsep i j hsim.1 hsim.2 t₀ ht₀J
      rw [← Real.sqrt_sq (inv_nonneg.mpr hr0_pos.le)]
      refine Real.sqrt_le_sqrt (hr0_sq.trans ?_)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw_curr_nn) (by positivity)
    -- Bound `I([t₀, t]) ≤ I(J_{l-1}^s) + I(J_l^s)` since `[t₀, t] ⊆ J_{l-1}^s ∪ J_l^s`.
    have hI_split : TG.I_int i j (Icc t₀ t) ≤
        TG.I_int i j (blockTrunc T TG.N TG.t₁ (l - 1)) + TG.I_int i j (blockTrunc T TG.N TG.t₁ l) := by
      unfold TestGroup.I_int
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
      have hsub_union : Icc t₀ t ⊆ blockTrunc T TG.N TG.t₁ (l - 1) ∪ blockTrunc T TG.N TG.t₁ l := by
        intro u hu
        have huJ : u ∈ Icc 0 TG.t₁ := ⟨(TG.ht₀ ▸ ht₀J.1).trans hu.1, hu.2.trans ht.2.2⟩
        by_cases hle_mid : u ≤ ((l - 1 : ℕ) : ℝ) * blockLen T TG.N
        · left; exact ⟨⟨ht₀_mem.1.trans hu.1, hle_mid⟩, huJ⟩
        · right; exact ⟨⟨(le_of_not_ge hle_mid), hu.2.trans ht.1.2⟩, huJ⟩
      have hint1 : IntegrableOn (fun u => (TG.r i j u ^ 2)⁻¹) (blockTrunc T TG.N TG.t₁ (l - 1)) volume :=
        hr2_int.mono_set (by rw [GroupSystem.J, TG.ht₀]; exact blockTrunc_subset_Icc _ _ _ _)
      have hint2 : IntegrableOn (fun u => (TG.r i j u ^ 2)⁻¹) (blockTrunc T TG.N TG.t₁ l) volume :=
        hr2_int.mono_set (by rw [GroupSystem.J, TG.ht₀]; exact blockTrunc_subset_Icc _ _ _ _)
      calc ∫ u in Icc t₀ t, (TG.r i j u ^ 2)⁻¹
          ≤ ∫ u in blockTrunc T TG.N TG.t₁ (l - 1) ∪ blockTrunc T TG.N TG.t₁ l, (TG.r i j u ^ 2)⁻¹ :=
            setIntegral_mono_set (hint1.union hint2)
              (Eventually.of_forall fun u => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2))
              (Eventually.of_forall hsub_union)
        _ ≤ (∫ u in blockTrunc T TG.N TG.t₁ (l - 1), (TG.r i j u ^ 2)⁻¹) +
            (∫ u in blockTrunc T TG.N TG.t₁ l, (TG.r i j u ^ 2)⁻¹) := by
            -- `∫_{A ∪ B} f = ∫_A f + ∫_{B \ A} f ≤ ∫_A f + ∫_B f` for `f ≥ 0`.
            have hunion : blockTrunc T TG.N TG.t₁ (l - 1) ∪ blockTrunc T TG.N TG.t₁ l =
                blockTrunc T TG.N TG.t₁ (l - 1) ∪
                  (blockTrunc T TG.N TG.t₁ l \ blockTrunc T TG.N TG.t₁ (l - 1)) :=
              (Set.union_sdiff_self).symm
            rw [hunion, setIntegral_union disjoint_sdiff_self_right
              ((blockTrunc_measurableSet _ _ _ _).diff (blockTrunc_measurableSet _ _ _ _))
              hint1 (hint2.mono_set Set.sdiff_subset)]
            exact add_le_add le_rfl (setIntegral_mono_set hint2
              (Eventually.of_forall fun u => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2))
              (Eventually.of_forall Set.sdiff_subset))
    have hI_term : 2 * C12 * TG.N * TG.I_int i j (Icc t₀ t) ≤
        2 * C12 * Real.sqrt (2 * C12) *
          Real.sqrt (A₀ * TG.N * Real.log TG.N * (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l)) := by
      have h1 := hI_block (l - 1) (by omega)
      have h2 := hI_block l hl1
      have hsum_sqrt :
          Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) / TG.N) +
            Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ l / TG.N) ≤
          Real.sqrt 2 * Real.sqrt (A₀ * Real.log TG.N *
            (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l) / TG.N) := by
        have ha_nn : 0 ≤ A₀ * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) / TG.N := by positivity
        have hb_nn : 0 ≤ A₀ * Real.log TG.N * blockWeight TG i j T A₀ l / TG.N := by positivity
        have hsq : (Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) / TG.N) +
            Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ l / TG.N)) ^ 2 ≤
            (Real.sqrt 2 * Real.sqrt (A₀ * Real.log TG.N *
              (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l) / TG.N)) ^ 2 := by
          have h3 : (Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) / TG.N) +
              Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ l / TG.N)) ^ 2 ≤
              2 * (A₀ * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) / TG.N +
                A₀ * Real.log TG.N * blockWeight TG i j T A₀ l / TG.N) := by
            have hsq1 := Real.sq_sqrt ha_nn
            have hsq2 := Real.sq_sqrt hb_nn
            nlinarith [sq_nonneg (Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) / TG.N) -
              Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ l / TG.N))]
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
          linarith [show A₀ * Real.log TG.N * (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l) / TG.N =
            A₀ * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) / TG.N +
              A₀ * Real.log TG.N * blockWeight TG i j T A₀ l / TG.N by ring]
        calc Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) / TG.N) +
              Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ l / TG.N)
            = Real.sqrt ((Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) / TG.N) +
                Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ l / TG.N)) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((Real.sqrt 2 * Real.sqrt (A₀ * Real.log TG.N *
                (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l) / TG.N)) ^ 2) :=
              Real.sqrt_le_sqrt hsq
          _ = Real.sqrt 2 * Real.sqrt (A₀ * Real.log TG.N *
                (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l) / TG.N) :=
              Real.sqrt_sq (by positivity)
      have hsqrt_N : TG.N * Real.sqrt (A₀ * Real.log TG.N *
          (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l) / TG.N) =
          Real.sqrt (A₀ * TG.N * Real.log TG.N *
            (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l)) := by
        calc TG.N * Real.sqrt (A₀ * Real.log TG.N *
              (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l) / TG.N)
            = Real.sqrt (TG.N ^ 2) * Real.sqrt (A₀ * Real.log TG.N *
                (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l) / TG.N) := by
              rw [Real.sqrt_sq hN_pos.le]
          _ = Real.sqrt (TG.N ^ 2 * (A₀ * Real.log TG.N *
                (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l) / TG.N)) :=
              (Real.sqrt_mul (sq_nonneg TG.N) _).symm
          _ = Real.sqrt (A₀ * TG.N * Real.log TG.N *
                (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l)) := by
              congr 1; field_simp [ne_of_gt hN_pos]
      have hsqrt_2C : Real.sqrt C12 * Real.sqrt 2 = Real.sqrt (2 * C12) := by
        rw [← Real.sqrt_mul hC12_pos.le, mul_comm]
      calc 2 * C12 * TG.N * TG.I_int i j (Icc t₀ t)
          ≤ 2 * C12 * TG.N * (Real.sqrt C12 *
              (Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ (l - 1) / TG.N) +
                Real.sqrt (A₀ * Real.log TG.N * blockWeight TG i j T A₀ l / TG.N))) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 2 * C12 * TG.N * (Real.sqrt C12 * (Real.sqrt 2 *
              Real.sqrt (A₀ * Real.log TG.N *
                (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l) / TG.N))) := by
            gcongr
        _ = 2 * C12 * (Real.sqrt C12 * Real.sqrt 2) *
              (TG.N * Real.sqrt (A₀ * Real.log TG.N *
                (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l) / TG.N)) := by ring
        _ = 2 * C12 * Real.sqrt (2 * C12) *
              Real.sqrt (A₀ * TG.N * Real.log TG.N *
                (blockWeight TG i j T A₀ (l - 1) + blockWeight TG i j T A₀ l)) := by
            rw [hsqrt_2C, hsqrt_N]
    have hinv := inv_r_le_of_impulse TG hsim hv_bound ht₀J htJ ht₀_le_t
    linarith

/-- Lemma 1.3 (`l:secant`, \eqref{eq:secant}): for two test groups on `[0, s]` with the same
`N ≥ 3` and `s ≤ T ≤ 1`, and interacting pairs `(i, j)` and `(i', j')`, for every block
`1 ≤ l ≤ blockCount N`,
`∫_{J_l^s} k(t) dt ≤ C' A₀ L √((w_{l-1} + w_l)(w'_{l-1} + w'_l))`
with `C'` independent of `A₀`, `N`, `T`, `s`. -/
theorem lemma_1_3 (k_star : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (k₁ k₂ : ℕ), k₁ ≤ k_star → k₂ ≤ k_star →
      ∀ (TG₁ : TestGroup k₁) (TG₂ : TestGroup k₂),
        TG₁.N = TG₂.N → TG₁.t₁ = TG₂.t₁ →
        TG₁.L₀ = L₀ → TG₁.G = G → TG₁.C₀ = C₀ → TG₁.Emax = Emax →
        TG₂.L₀ = L₀ → TG₂.G = G → TG₂.C₀ = C₀ → TG₂.Emax = Emax →
        ∀ {T A₀ : ℝ}, 0 < T → TG₁.t₁ ≤ T → 0 < A₀ →
          ∀ {i j : Fin k₁} {i' j' : Fin k₂}, TG₁.sim i j → TG₂.sim i' j' →
            ∀ l : ℕ, 1 ≤ l → l ≤ blockCount TG₁.N →
              ∫ t in blockTrunc T TG₁.N TG₁.t₁ l,
                secantKernel 2 TG₁.N (TG₁.r i j t) (TG₂.r i' j' t) ≤
                C' * A₀ * Real.log TG₁.N *
                  Real.sqrt ((blockWeight TG₁ i j T A₀ (l - 1) + blockWeight TG₁ i j T A₀ l) *
                    (blockWeight TG₂ i' j' T A₀ (l - 1) + blockWeight TG₂ i' j' T A₀ l)) := by
  obtain ⟨C12, hC12_pos, hC12⟩ := lemma_1_2 k_star L₀ G C₀ Emax hL₀ hG hC₀ hEmax
  let C_sup : ℝ := 1 + 2 * C12 * Real.sqrt (2 * C12)
  let C' : ℝ := 4 * C_sup * Real.sqrt C12
  have hC'_pos : 0 < C' := by positivity
  refine ⟨C', hC'_pos, ?_⟩
  intro k₁ k₂ hk₁ hk₂ TG₁ TG₂ hN_eq hs_eq hL1 hG1 hC1 hE1 hL2 hG2 hC2 hE2 T A₀ hT hsT hA₀
    i j i' j' hsim1 hsim2 l hl1 _hlm
  obtain ⟨hgm1, _, _, _, himp1⟩ := hC12 k₁ hk₁ TG₁ hL1 hG1 hC1 hE1
  obtain ⟨hgm2, _, _, _, himp2⟩ := hC12 k₂ hk₂ TG₂ hL2 hG2 hC2 hE2
  have hL_pos : 0 < Real.log TG₁.N := log_pos_of_three_le TG₁.hN3
  have hN_pos : 0 < TG₁.N := TG₁.hN
  have hv1 : ∀ p, ∀ u ∈ TG₁.J, ‖TG₁.v p u‖ ≤ C12 := fun p u hu =>
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hgm1 p u hu)
  have hv2 : ∀ p, ∀ u ∈ TG₂.J, ‖TG₂.v p u‖ ≤ C12 := fun p u hu =>
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hgm2 p u hu)
  obtain ⟨hsup1, hI1⟩ := block_sup_inv_r_and_I_bound TG₁ hsim1 hC12_pos hT hA₀ hv1
    (fun J' hJm hJs => (himp1 i j hsim1 J' hJm hJs).1) hl1
  obtain ⟨hsup2, hI2⟩ := block_sup_inv_r_and_I_bound TG₂ hsim2 hC12_pos hT hA₀ hv2
    (fun J' hJm hJs => (himp2 i' j' hsim2 J' hJm hJs).1) hl1
  let B := blockTrunc T TG₁.N TG₁.t₁ l
  have hB_eq2 : blockTrunc T TG₂.N TG₂.t₁ l = B := by simp only [B, hN_eq, hs_eq]
  let W1 := blockWeight TG₁ i j T A₀ (l - 1) + blockWeight TG₁ i j T A₀ l
  let W2 := blockWeight TG₂ i' j' T A₀ (l - 1) + blockWeight TG₂ i' j' T A₀ l
  have hW1_nn : 0 ≤ W1 :=
    add_nonneg (blockWeight_nonneg TG₁ hsim1 hT hA₀ _) (blockWeight_nonneg TG₁ hsim1 hT hA₀ _)
  have hW2_nn : 0 ≤ W2 :=
    add_nonneg (blockWeight_nonneg TG₂ hsim2 hT hA₀ _) (blockWeight_nonneg TG₂ hsim2 hT hA₀ _)
  let M1 := C_sup * Real.sqrt (A₀ * TG₁.N * Real.log TG₁.N * W1)
  let M2 := C_sup * Real.sqrt (A₀ * TG₁.N * Real.log TG₁.N * W2)
  have hB_sub1 : B ⊆ TG₁.J := by rw [GroupSystem.J, TG₁.ht₀]; exact blockTrunc_subset_Icc _ _ _ _
  have hB_sub2 : B ⊆ TG₂.J := by rw [GroupSystem.J, TG₂.ht₀, ← hs_eq]; exact blockTrunc_subset_Icc _ _ _ _
  have hr1_cont : ContinuousOn (TG₁.r i j) B :=
    (((TG₁.hx_cont i).sub (TG₁.hx_cont j)).norm).mono hB_sub1
  have hr2_cont : ContinuousOn (TG₂.r i' j') B :=
    (((TG₂.hx_cont i').sub (TG₂.hx_cont j')).norm).mono hB_sub2
  have hB_compact : IsCompact B := isCompact_Icc.inter isCompact_Icc
  have hint_lhs : IntegrableOn (fun t => secantKernel 2 TG₁.N (TG₁.r i j t) (TG₂.r i' j' t)) B volume := by
    refine ContinuousOn.integrableOn_compact hB_compact ?_
    unfold secantKernel
    refine (continuousOn_const.div ((continuousOn_const.mul hr1_cont).mul hr2_cont) fun t ht => ?_).mul
      ((hr1_cont.inv₀ fun t ht => ne_of_gt (TG₁.hsep i j hsim1.1 hsim1.2 t (hB_sub1 ht))).add
       (hr2_cont.inv₀ fun t ht => ne_of_gt (TG₂.hsep i' j' hsim2.1 hsim2.2 t (hB_sub2 ht))))
    exact ne_of_gt (mul_pos (mul_pos hN_pos (TG₁.hsep i j hsim1.1 hsim1.2 t (hB_sub1 ht)))
      (TG₂.hsep i' j' hsim2.1 hsim2.2 t (hB_sub2 ht)))
  have hint_r1 : IntegrableOn (fun t => (TG₁.r i j t ^ 2)⁻¹) B volume :=
    ((hr1_cont.pow 2).inv₀ fun t ht =>
      pow_ne_zero 2 (ne_of_gt (TG₁.hsep i j hsim1.1 hsim1.2 t (hB_sub1 ht)))).integrableOn_compact hB_compact
  have hint_r2 : IntegrableOn (fun t => (TG₂.r i' j' t ^ 2)⁻¹) B volume :=
    ((hr2_cont.pow 2).inv₀ fun t ht =>
      pow_ne_zero 2 (ne_of_gt (TG₂.hsep i' j' hsim2.1 hsim2.2 t (hB_sub2 ht)))).integrableOn_compact hB_compact
  have hpt : ∀ t ∈ B,
      secantKernel 2 TG₁.N (TG₁.r i j t) (TG₂.r i' j' t) ≤
        2 * M2 * (TG₁.N⁻¹ * (TG₁.r i j t ^ 2)⁻¹) + 2 * M1 * (TG₁.N⁻¹ * (TG₂.r i' j' t ^ 2)⁻¹) := by
    intro t ht
    have hr1 : 0 < TG₁.r i j t := TG₁.hsep i j hsim1.1 hsim1.2 t (hB_sub1 ht)
    have hr2 : 0 < TG₂.r i' j' t := TG₂.hsep i' j' hsim2.1 hsim2.2 t (hB_sub2 ht)
    have h1 : (TG₁.r i j t)⁻¹ ≤ M1 := hsup1 t ht
    have h2 : (TG₂.r i' j' t)⁻¹ ≤ M2 := by
      have := hsup2 t (hB_eq2.symm ▸ ht)
      rwa [← hN_eq] at this
    have hexp : secantKernel 2 TG₁.N (TG₁.r i j t) (TG₂.r i' j' t) =
        2 * (TG₂.r i' j' t)⁻¹ * (TG₁.N⁻¹ * (TG₁.r i j t ^ 2)⁻¹) +
        2 * (TG₁.r i j t)⁻¹ * (TG₁.N⁻¹ * (TG₂.r i' j' t ^ 2)⁻¹) := by
      unfold secantKernel; field_simp [ne_of_gt hN_pos, ne_of_gt hr1, ne_of_gt hr2]
    rw [hexp]
    gcongr
  have hint_le := setIntegral_mono_on hint_lhs
    (((hint_r1.const_mul TG₁.N⁻¹).const_mul (2 * M2)).add
      ((hint_r2.const_mul TG₁.N⁻¹).const_mul (2 * M1)))
    (blockTrunc_measurableSet _ _ _ _) hpt
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_add ((hint_r1.const_mul TG₁.N⁻¹).const_mul (2 * M2))
      ((hint_r2.const_mul TG₁.N⁻¹).const_mul (2 * M1)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hint_le
  have hI1_le : TG₁.I_int i j B ≤ Real.sqrt C12 * Real.sqrt (A₀ * Real.log TG₁.N * W1 / TG₁.N) := by
    refine hI1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (blockWeight_nonneg TG₁ hsim1 hT hA₀ _))
        (by positivity)) hN_pos.le
  have hI2_le : TG₂.I_int i' j' B ≤ Real.sqrt C12 * Real.sqrt (A₀ * Real.log TG₁.N * W2 / TG₁.N) := by
    have h := hB_eq2 ▸ hI2
    rw [← hN_eq] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (blockWeight_nonneg TG₂ hsim2 hT hA₀ _))
        (by positivity)) hN_pos.le
  have hprod1 : M2 * TG₁.I_int i j B ≤ C_sup * Real.sqrt C12 * A₀ * Real.log TG₁.N * Real.sqrt (W1 * W2) := by
    have hM2_nn : 0 ≤ M2 := by positivity
    calc M2 * TG₁.I_int i j B
        ≤ M2 * (Real.sqrt C12 * Real.sqrt (A₀ * Real.log TG₁.N * W1 / TG₁.N)) :=
          mul_le_mul_of_nonneg_left hI1_le hM2_nn
      _ = C_sup * Real.sqrt C12 *
          (Real.sqrt (A₀ * TG₁.N * Real.log TG₁.N * W2) * Real.sqrt (A₀ * Real.log TG₁.N * W1 / TG₁.N)) := by
          simp only [M2]; ring
      _ = C_sup * Real.sqrt C12 * A₀ * Real.log TG₁.N * Real.sqrt (W1 * W2) := by
          rw [← Real.sqrt_mul (by positivity)]
          have hcalc : (A₀ * TG₁.N * Real.log TG₁.N * W2) * (A₀ * Real.log TG₁.N * W1 / TG₁.N) =
              (A₀ * Real.log TG₁.N) ^ 2 * (W1 * W2) := by
            field_simp [ne_of_gt hN_pos]
          rw [hcalc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          ring
  have hprod2 : M1 * TG₂.I_int i' j' B ≤ C_sup * Real.sqrt C12 * A₀ * Real.log TG₁.N * Real.sqrt (W1 * W2) := by
    have hM1_nn : 0 ≤ M1 := by positivity
    calc M1 * TG₂.I_int i' j' B
        ≤ M1 * (Real.sqrt C12 * Real.sqrt (A₀ * Real.log TG₁.N * W2 / TG₁.N)) :=
          mul_le_mul_of_nonneg_left hI2_le hM1_nn
      _ = C_sup * Real.sqrt C12 *
          (Real.sqrt (A₀ * TG₁.N * Real.log TG₁.N * W1) * Real.sqrt (A₀ * Real.log TG₁.N * W2 / TG₁.N)) := by
          simp only [M1]; ring
      _ = C_sup * Real.sqrt C12 * A₀ * Real.log TG₁.N * Real.sqrt (W1 * W2) := by
          rw [← Real.sqrt_mul (by positivity)]
          have hcalc : (A₀ * TG₁.N * Real.log TG₁.N * W1) * (A₀ * Real.log TG₁.N * W2 / TG₁.N) =
              (A₀ * Real.log TG₁.N) ^ 2 * (W1 * W2) := by
            field_simp [ne_of_gt hN_pos]
          rw [hcalc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          ring
  have hI1_def : TG₁.N⁻¹ * ∫ t in B, (TG₁.r i j t ^ 2)⁻¹ = TG₁.I_int i j B := rfl
  have hI2_def : TG₁.N⁻¹ * ∫ t in B, (TG₂.r i' j' t ^ 2)⁻¹ = TG₂.I_int i' j' B := by
    unfold TestGroup.I_int; rw [hN_eq]
  rw [hI1_def, hI2_def] at hint_le
  have hgoal : 2 * M2 * TG₁.I_int i j B + 2 * M1 * TG₂.I_int i' j' B ≤
      C' * A₀ * Real.log TG₁.N * Real.sqrt (W1 * W2) := by
    unfold C'; linarith
  exact hint_le.trans hgoal

end Section1
end CoulombR3
