import CoulombR3.Section1.Secant

/-!
# Second moment of `r q` on a test group

The shell bound `TestGroup.shell_volume_bound` is \eqref{eq:distfn}. Summing it over the
`O(L^2)` dyadic regions `r ≍ p`, `q ≍ Q` bounds the second-moment density of the weight
\eqref{eq:w}. If `r q ≥ b₀` throughout `[0, s]`, the weight is then at most that second
moment divided by `b₀²`.
-/

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-- Every `q ∈ (0, 1]` lies in a dyadic shell `2^{-(n+1)} < q ≤ 2^{-n}`. -/
lemma exists_dyadic_shell {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ n : ℕ, ((2 : ℝ) ^ (n + 1))⁻¹ < q ∧ q ≤ ((2 : ℝ) ^ n)⁻¹ ∧
      (n : ℝ) ≤ Real.logb 2 q⁻¹ := by
  have hqinv : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1
  have hlog_nn : 0 ≤ Real.logb 2 q⁻¹ :=
    Real.logb_nonneg (by norm_num) hqinv
  let n : ℕ := Nat.floor (Real.logb 2 q⁻¹)
  have hn_le : (n : ℝ) ≤ Real.logb 2 q⁻¹ := Nat.floor_le hlog_nn
  have hn_lt : Real.logb 2 q⁻¹ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow_le : (2 : ℝ) ^ n ≤ q⁻¹ := by
    have h1 : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 q⁻¹) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hn_le
    rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hq0)] at h1
    exact h1
  have hpow_lt : q⁻¹ < (2 : ℝ) ^ (n + 1) := by
    have h1 : (2 : ℝ) ^ (Real.logb 2 q⁻¹) < (2 : ℝ) ^ ((n : ℝ) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hn_lt
    rw [Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hq0)] at h1
    have hcast : (2 : ℝ) ^ ((n : ℝ) + 1) = (2 : ℝ) ^ (n + 1) := by
      rw [← Real.rpow_natCast]
      congr 1
      simp
    rwa [hcast] at h1
  refine ⟨n, ?_, ?_, hn_le⟩
  · have hlt := (inv_lt_inv₀ (pow_pos (by norm_num : (0 : ℝ) < 2) (n + 1))
      (inv_pos.mpr hq0)).mpr hpow_lt
    simpa using hlt
  · have hle := inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 2) n) hpow_le
    simpa using hle

/-- A nonnegative integrable function is at most the sum of its integrals over any measurable
cover. Overlaps only increase the right-hand side. -/
lemma integral_le_sum_pieces {ι : Type*} {f : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hf : IntegrableOn f s)
    (hf0 : ∀ t ∈ s, 0 ≤ f t) (ιs : Finset ι) (piece : ι → Set ℝ)
    (hmeas : ∀ i ∈ ιs, MeasurableSet (piece i))
    (hsub : ∀ i ∈ ιs, piece i ⊆ s)
    (hcover : ∀ t ∈ s, ∃ i ∈ ιs, t ∈ piece i) :
    ∫ t in s, f t ≤ ∑ i ∈ ιs, ∫ t in piece i, f t := by
  classical
  let g : ι → ℝ → ℝ := fun i t => (piece i).indicator f t
  have hg_int : ∀ i ∈ ιs, IntegrableOn (g i) s := fun i hi =>
    hf.indicator (hmeas i hi)
  have hdom : ∀ t ∈ s, f t ≤ ∑ i ∈ ιs, g i t := by
    intro t ht
    obtain ⟨i, hi, hit⟩ := hcover t ht
    have hgi : g i t = f t := by
      simp [g, Set.indicator_of_mem hit]
    have hnn : ∀ j ∈ ιs, 0 ≤ g j t := by
      intro j hj
      by_cases htj : t ∈ piece j
      · rw [show g j t = f t by simp [g, Set.indicator_of_mem htj]]
        exact hf0 t (hsub j hj htj)
      · rw [show g j t = 0 by simp [g, Set.indicator_of_notMem htj]]
    calc f t = g i t := hgi.symm
      _ ≤ ∑ j ∈ ιs, g j t := Finset.single_le_sum hnn hi
  have hsum_int : IntegrableOn (fun t => ∑ i ∈ ιs, g i t) s :=
    integrable_finsetSum ιs fun i hi => hg_int i hi
  have hmono := setIntegral_mono_on hf hsum_int hs hdom
  rw [integral_finsetSum ιs fun i hi => hg_int i hi] at hmono
  refine hmono.trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  rw [setIntegral_indicator (hmeas i hi), Set.inter_eq_right.mpr (hsub i hi)]

namespace TestGroup

/-- On a shell `q ≤ Q ≤ 1`, the separation satisfies `r ≥ c_r / (N Q²)`. -/
lemma qShell_r_lower {k : ℕ} (TG : TestGroup k) {k_star : ℕ} (hk : k ≤ k_star)
    {i j : Fin k} (hsim : TG.sim i j)
    {Q : ℝ} (hQ : 0 < Q) (hQ1 : Q ≤ 1) {t : ℝ} (ht : t ∈ TG.J)
    (hq : TG.qScale i j t ≤ Q) :
    min 1 (gmConst k_star TG.G TG.C₀ TG.Emax)⁻¹ / (TG.N * Q ^ 2) ≤ TG.r i j t := by
  let C_gm : ℝ := gmConst k_star TG.G TG.C₀ TG.Emax
  have hG : 0 ≤ TG.G := TG.hG
  have hC₀ : 0 < TG.C₀ := TG.hC₀
  have hEmax : 0 ≤ TG.Emax := TG.hEmax
  have hC_gm_pos : 0 < C_gm := by
    unfold C_gm gmConst
    positivity
  let c_r : ℝ := min 1 (C_gm⁻¹)
  have hN : 0 < TG.N := TG.hN
  have hr_pos : 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2 t ht
  obtain ⟨_, _, hgm_r, _⟩ := TG.apriori_bounds hk
  by_cases hq1 : TG.qScale i j t = 1
  · have hQ1 : 1 ≤ Q := hq1 ▸ hq
    have hr1 := hgm_r i j hsim t ht
    have hr_lb' : (C_gm * TG.N)⁻¹ ≤ TG.r i j t := by
      have h1 := inv_anti₀ (inv_pos.mpr (mul_pos hN hr_pos)) hr1
      rw [inv_inv] at h1
      calc (C_gm * TG.N)⁻¹ = C_gm⁻¹ * TG.N⁻¹ := mul_inv _ _
        _ ≤ (TG.N * TG.r i j t) * TG.N⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hN.le)
        _ = TG.r i j t := by field_simp [ne_of_gt hN]
    have hcr : c_r ≤ C_gm⁻¹ := min_le_right _ _
    have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
    calc c_r / (TG.N * Q ^ 2) ≤ C_gm⁻¹ / (TG.N * 1) := by
          refine div_le_div₀ (inv_nonneg.mpr hC_gm_pos.le) hcr (mul_pos hN one_pos)
            (mul_le_mul_of_nonneg_left hQ2 hN.le)
      _ = (C_gm * TG.N)⁻¹ := by field_simp [ne_of_gt hC_gm_pos, ne_of_gt hN]
      _ ≤ TG.r i j t := hr_lb'
  · have hq_eq : TG.qScale i j t =
        TG.r i j t + ‖TG.vRel i j t‖ + (Real.sqrt (TG.N * TG.r i j t))⁻¹ :=
      min_eq_right (by
        by_contra hgt
        push Not at hgt
        exact hq1 (min_eq_left hgt.le))
    have hsqrt_le : (Real.sqrt (TG.N * TG.r i j t))⁻¹ ≤ Q := by
      have h1 : 0 ≤ TG.r i j t := hr_pos.le
      have h2 : 0 ≤ ‖TG.vRel i j t‖ := norm_nonneg _
      linarith
    have hsq : (TG.N * TG.r i j t)⁻¹ ≤ Q ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsqrt_le 2
      rwa [inv_pow, Real.sq_sqrt (mul_pos hN hr_pos).le] at h1
    have hrlb : (TG.N * Q ^ 2)⁻¹ ≤ TG.r i j t := by
      have h1 := inv_anti₀ (inv_pos.mpr (mul_pos hN hr_pos)) hsq
      rw [inv_inv] at h1
      calc (TG.N * Q ^ 2)⁻¹ = (Q ^ 2)⁻¹ * TG.N⁻¹ := by rw [mul_inv, mul_comm]
        _ ≤ (TG.N * TG.r i j t) * TG.N⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hN.le)
        _ = TG.r i j t := by field_simp [ne_of_gt hN]
    have hcr1 : c_r ≤ 1 := min_le_left _ _
    calc c_r / (TG.N * Q ^ 2) ≤ 1 / (TG.N * Q ^ 2) :=
          div_le_div_of_nonneg_right hcr1 (by positivity)
      _ = (TG.N * Q ^ 2)⁻¹ := one_div _
      _ ≤ TG.r i j t := hrlb

set_option maxHeartbeats 2000000 in
/-- The second-moment density of \eqref{eq:w} is `O((log N)^4)`, with a constant depending
only on the test-group parameters. -/
theorem rq_moment_integral_le (k_star : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k),
        TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
        ∀ i j, TG.sim i j →
          ∫ t in TG.J, (1 + |Real.log (TG.qScale i j t)|) ^ 2 *
              (TG.qScale i j t / TG.r i j t) ≤
            C * (Real.log TG.N) ^ 4 := by
  let C_gm : ℝ := gmConst k_star G C₀ Emax
  have hC_gm_pos : 0 < C_gm := by
    unfold C_gm gmConst
    positivity
  obtain ⟨Cshell, hCshell_pos, hshell⟩ :=
    shell_volume_bound k_star L₀ G C₀ Emax hL₀ hG hC₀ hEmax
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    by_contra hge
    push Not at hge
    have hexp_sq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have h4 : (4 : ℝ) ≤ Real.exp (1 / 2) ^ 2 := by nlinarith
    rw [hexp_sq] at h4
    linarith [Real.exp_one_lt_d9]
  let lc : ℝ := Real.log (C_gm + 1)
  have hlc_nn : 0 ≤ lc := Real.log_nonneg (by linarith)
  let C : ℝ := 588 * Cshell * (6 + lc / Real.log 2) + 4
  have hC_pos : 0 < C := by
    have hden : 0 < 6 + lc / Real.log 2 := by positivity
    unfold C
    nlinarith [hCshell_pos, hden]
  refine ⟨C, hC_pos, ?_⟩
  intro k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim
  have hN : 0 < TG.N := TG.hN
  have hLgt : 1 < Real.log TG.N := one_lt_log_of_three_le TG.hN3
  have hL1 : (1 : ℝ) ≤ Real.log TG.N := le_of_lt hLgt
  let L : ℝ := Real.log TG.N
  let log2 : ℝ := Real.log 2
  have hdiv_le : L / log2 ≤ 2 * L := by
    rw [div_le_iff₀ hlog2]
    nlinarith
  let nMax : ℕ := Nat.ceil (L / log2) + 2
  have hnMax : (nMax + 1 : ℝ) ≤ 6 * L := by
    have hceil : (Nat.ceil (L / log2) : ℝ) ≤ L / log2 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (div_nonneg (le_of_lt (lt_trans zero_lt_one hLgt)) hlog2.le))
    have hn : (nMax : ℝ) ≤ L / log2 + 3 := by
      have hcast : (nMax : ℝ) = (Nat.ceil (L / log2) : ℝ) + 2 := by
        simp [nMax, Nat.cast_add]
      linarith
    linarith
  let c_r : ℝ := min 1 (C_gm⁻¹)
  have hc_r_pos : 0 < c_r := lt_min one_pos (inv_pos.mpr hC_gm_pos)
  have hcr_le : c_r⁻¹ ≤ C_gm + 1 := by
    by_cases hmin : (1 : ℝ) ≤ C_gm⁻¹
    · have hc : c_r = 1 := by
        unfold c_r
        rw [min_eq_left hmin]
      rw [hc, inv_one]
      linarith
    · push Not at hmin
      have hc : c_r = C_gm⁻¹ := by
        unfold c_r
        rw [min_eq_right hmin.le]
      rw [hc, inv_inv]
      linarith
  have hlog_cr : Real.log c_r⁻¹ ≤ lc := by
    unfold lc
    exact Real.log_le_log (inv_pos.mpr hc_r_pos) hcr_le
  let mMax : ℕ := Nat.ceil (Real.log (TG.N / c_r) / log2) + 2
  have hlog_ratio : Real.log (TG.N / c_r) = L + Real.log c_r⁻¹ := by
    have hpos : 0 < TG.N / c_r := div_pos hN hc_r_pos
    rw [div_eq_mul_inv, Real.log_mul (ne_of_gt hN) (inv_ne_zero (ne_of_gt hc_r_pos))]
  have hmMax : (mMax + 1 : ℝ) ≤ (6 + lc / log2) * L := by
    have hceil : (Nat.ceil (Real.log (TG.N / c_r) / log2) : ℝ) ≤
        Real.log (TG.N / c_r) / log2 + 1 := by
      have hratio_ge : (1 : ℝ) ≤ TG.N / c_r :=
        (one_le_div hc_r_pos).mpr (le_trans (min_le_left _ _) (by linarith [TG.hN3]))
      exact le_of_lt (Nat.ceil_lt_add_one
        (div_nonneg (Real.log_nonneg hratio_ge) hlog2.le))
    have hm : (mMax : ℝ) ≤ Real.log (TG.N / c_r) / log2 + 3 := by
      have hcast : (mMax : ℝ) = (Nat.ceil (Real.log (TG.N / c_r) / log2) : ℝ) + 2 := by
        simp [mMax, Nat.cast_add]
      linarith
    have hratio_le : Real.log (TG.N / c_r) ≤ L + lc := by
      rw [hlog_ratio]
      linarith
    have hstep : (mMax + 1 : ℝ) ≤ (L + lc) / log2 + 4 := by
      have hdiv : Real.log (TG.N / c_r) / log2 ≤ (L + lc) / log2 :=
        div_le_div_of_nonneg_right hratio_le hlog2.le
      linarith
    have htwo : (L + lc) / log2 ≤ 2 * L + lc / log2 := by
      rw [add_div]
      linarith
    have hfin : 2 * L + lc / log2 + 4 ≤ (6 + lc / log2) * L := by
      have hLpos : 0 < L := lt_trans zero_lt_one hLgt
      have : 4 ≤ 4 * L := by nlinarith
      have hrest : lc / log2 ≤ (lc / log2) * L := by
        have hcoe : 0 ≤ lc / log2 := div_nonneg hlc_nn hlog2.le
        nlinarith
      nlinarith
    linarith
  classical
  let rE : ℝ → ℝ := fun t => if t ∈ TG.J then TG.r i j t else 1
  let qE : ℝ → ℝ := fun t => if t ∈ TG.J then TG.qScale i j t else 1
  have hr_cont : ContinuousOn (TG.r i j) TG.J := ((TG.hx_cont i).sub (TG.hx_cont j)).norm
  have hq_cont : ContinuousOn (TG.qScale i j) TG.J := TG.qScale_continuousOn hsim
  have hrE_meas : Measurable rE :=
    hr_cont.measurable_piecewise continuousOn_const measurableSet_Icc
  have hqE_meas : Measurable qE :=
    hq_cont.measurable_piecewise continuousOn_const measurableSet_Icc
  have hrE_eq : ∀ t ∈ TG.J, rE t = TG.r i j t := fun t ht => by simp [rE, ht]
  have hqE_eq : ∀ t ∈ TG.J, qE t = TG.qScale i j t := fun t ht => by simp [qE, ht]
  let f : ℝ → ℝ := fun t =>
    (1 + |Real.log (TG.qScale i j t)|) ^ 2 * (TG.qScale i j t / TG.r i j t)
  have hf_cont : ContinuousOn f TG.J := by
    unfold f
    refine ((continuousOn_const.add
      ((hq_cont.log fun t ht => ne_of_gt (TG.qScale_pos hsim ht)).abs)).pow 2).mul
      (hq_cont.div hr_cont fun t ht => ne_of_gt (TG.hsep i j hsim.1 hsim.2 t ht))
  have hf_int : IntegrableOn f TG.J := hf_cont.integrableOn_compact isCompact_Icc
  have hf0 : ∀ t ∈ TG.J, 0 ≤ f t := by
    intro t ht
    have hr : 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2 t ht
    have hq : 0 < TG.qScale i j t := TG.qScale_pos hsim ht
    positivity
  have habs_log : ∀ t ∈ TG.J, |Real.log (TG.qScale i j t)| ≤ L := by
    intro t ht
    have hq : 0 < TG.qScale i j t := TG.qScale_pos hsim ht
    have hle1 : TG.qScale i j t ≤ 1 := TG.qScale_le_one i j t
    have hge : TG.N ^ (-(1 / 3 : ℝ)) ≤ TG.qScale i j t := TG.qScale_ge_N_neg_third hsim ht
    have hlog_nonpos : Real.log (TG.qScale i j t) ≤ 0 :=
      (Real.log_nonpos_iff hq.le).mpr hle1
    rw [abs_of_nonpos hlog_nonpos, neg_le]
    have hlog_ge : Real.log (TG.N ^ (-(1 / 3 : ℝ))) ≤ Real.log (TG.qScale i j t) :=
      Real.log_le_log (Real.rpow_pos_of_pos hN _) hge
    have hpow : Real.log (TG.N ^ (-(1 / 3 : ℝ))) = -(1 / 3) * L := by
      rw [Real.log_rpow hN]
    linarith
  let large : Set ℝ := {t | t ∈ TG.J ∧ 1 < rE t}
  let small : Set ℝ := {t | t ∈ TG.J ∧ rE t ≤ 1}
  have hJmeas : MeasurableSet TG.J := by
    simpa [GroupSystem.J] using (measurableSet_Icc : MeasurableSet (Icc TG.t₀ TG.t₁))
  have hlarge_meas : MeasurableSet large := by
    have hs : large = TG.J ∩ {t | 1 < rE t} := by
      ext t
      simp [large]
    rw [hs]
    exact hJmeas.inter (measurableSet_lt measurable_const hrE_meas)
  have hsmall_meas : MeasurableSet small := by
    have hs : small = TG.J ∩ {t | rE t ≤ 1} := by
      ext t
      simp [small]
    rw [hs]
    exact hJmeas.inter (measurableSet_le hrE_meas measurable_const)
  have hdisj : Disjoint large small := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact lt_irrefl _ (lt_of_lt_of_le ht1.2 (ht2.2))
  have hun : large ∪ small = TG.J := by
    ext t
    constructor
    · rintro (ht | ht) <;> exact ht.1
    · intro ht
      by_cases h1 : 1 < rE t
      · exact Or.inl ⟨ht, h1⟩
      · push Not at h1
        exact Or.inr ⟨ht, h1⟩
  have hlarge_int : IntegrableOn f large := hf_int.mono_set fun t ht => ht.1
  have hsmall_int : IntegrableOn f small := hf_int.mono_set fun t ht => ht.1
  have hsplit : ∫ t in TG.J, f t = (∫ t in large, f t) + ∫ t in small, f t := by
    have hun' : TG.J = large ∪ small := hun.symm
    rw [hun']
    exact setIntegral_union hdisj hsmall_meas hlarge_int hsmall_int
  have hlarge_le : ∫ t in large, f t ≤ 4 * L ^ 4 := by
    have hpt : ∀ t ∈ large, f t ≤ (1 + L) ^ 2 := by
      intro t ht
      have htJ : t ∈ TG.J := ht.1
      have hr : 1 < TG.r i j t := by
        have hlt : 1 < rE t := ht.2
        simpa [hrE_eq t htJ] using hlt
      have hq : 0 < TG.qScale i j t := TG.qScale_pos hsim htJ
      have hq1 : TG.qScale i j t ≤ 1 := TG.qScale_le_one i j t
      have habs := habs_log t htJ
      have hqr : TG.qScale i j t / TG.r i j t ≤ 1 := by
        rw [div_le_one (zero_lt_one.trans hr)]
        exact hq1.trans hr.le
      have hbase : 1 + |Real.log (TG.qScale i j t)| ≤ 1 + L := by linarith
      have hsq : (1 + |Real.log (TG.qScale i j t)|) ^ 2 ≤ (1 + L) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbase 2
      have hf_le : f t ≤ (1 + L) ^ 2 * 1 := by
        unfold f
        exact mul_le_mul hsq hqr (div_nonneg hq.le (zero_le_one.trans hr.le)) (by positivity)
      simpa using hf_le
    have hvol : volume large ≤ ENNReal.ofReal 1 := by
      have hsub : large ⊆ TG.J := fun t ht => ht.1
      refine (measure_mono hsub).trans ?_
      change volume (Icc TG.t₀ TG.t₁) ≤ ENNReal.ofReal 1
      rw [Real.volume_Icc, TG.ht₀, sub_zero]
      exact ENNReal.ofReal_le_ofReal TG.s_le_one
    have hintM : IntegrableOn (fun _ => (1 + L) ^ 2) large :=
      integrableOn_const (hs := ne_of_lt (lt_of_le_of_lt hvol ENNReal.ofReal_lt_top))
    have hmono := setIntegral_mono_on hlarge_int hintM hlarge_meas hpt
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hreal : volume.real large ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one hvol
    have hmul : (1 + L) ^ 2 * volume.real large ≤ (1 + L) ^ 2 := by
      nlinarith [sq_nonneg (1 + L)]
    have h14 : (1 + L) ^ 2 ≤ 4 * L ^ 4 := by
      have h12 : 1 + L ≤ 2 * L := by linarith
      have hsq : (1 + L) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by linarith) h12 2
      have h4 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
      have hL2 : 1 ≤ L ^ 2 := by nlinarith
      have hpow : L ^ 2 ≤ L ^ 4 := by
        have hmul : L ^ 2 * 1 ≤ L ^ 2 * L ^ 2 :=
          mul_le_mul_of_nonneg_left hL2 (sq_nonneg L)
        calc L ^ 2 = L ^ 2 * 1 := by ring
          _ ≤ L ^ 2 * L ^ 2 := hmul
          _ = L ^ 4 := by ring
      nlinarith
    linarith
  let Qn : ℕ → ℝ := fun n => ((2 : ℝ) ^ n)⁻¹
  let pm : ℕ → ℝ := fun m => ((2 : ℝ) ^ m)⁻¹
  let idx : Finset (ℕ × ℕ) := Finset.range (nMax + 1) ×ˢ Finset.range (mMax + 1)
  let piece : ℕ × ℕ → Set ℝ := fun nm =>
    {t | t ∈ small ∧ Qn nm.1 / 2 < qE t ∧ qE t ≤ Qn nm.1 ∧
      pm nm.2 / 2 < rE t ∧ rE t ≤ pm nm.2}
  have hpiece_meas : ∀ nm ∈ idx, MeasurableSet (piece nm) := by
    intro nm _
    exact hsmall_meas.inter
      ((measurableSet_lt measurable_const hqE_meas).inter
        ((measurableSet_le hqE_meas measurable_const).inter
          ((measurableSet_lt measurable_const hrE_meas).inter
            (measurableSet_le hrE_meas measurable_const))))
  have hpiece_sub : ∀ nm ∈ idx, piece nm ⊆ small := fun _ _ t ht => ht.1
  have hcover : ∀ t ∈ small, ∃ nm ∈ idx, t ∈ piece nm := by
    intro t ht
    have htJ : t ∈ TG.J := ht.1
    have hr_le : TG.r i j t ≤ 1 := by simpa [hrE_eq t htJ] using ht.2
    have hq0 : 0 < TG.qScale i j t := TG.qScale_pos hsim htJ
    have hq1 : TG.qScale i j t ≤ 1 := TG.qScale_le_one i j t
    obtain ⟨n, hn_gt, hn_le, hn_log⟩ := exists_dyadic_shell hq0 hq1
    have hQpos : 0 < Qn n := by positivity
    have hQ1 : Qn n ≤ 1 := by
      unfold Qn
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hq_le_Q : TG.qScale i j t ≤ Qn n := hn_le
    have hhalf : Qn n / 2 = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      unfold Qn
      rw [pow_succ, mul_inv]
      ring
    have hq_gt : Qn n / 2 < TG.qScale i j t := by rwa [hhalf]
    have hr_lb := TG.qShell_r_lower hk hsim hQpos hQ1 htJ hq_le_Q
    have hcr_same : min 1 (gmConst k_star TG.G TG.C₀ TG.Emax)⁻¹ = c_r := by
      rw [hG_eq, hC₀_eq, hE_eq]
    rw [hcr_same] at hr_lb
    have hr_ge : c_r / TG.N ≤ TG.r i j t := by
      have hQ2 : Qn n ^ 2 ≤ 1 := by nlinarith [hQ1, hQpos]
      have hden : TG.N * Qn n ^ 2 ≤ TG.N := by
        nlinarith [sq_nonneg (Qn n), hN.le]
      have hdiv : c_r / TG.N ≤ c_r / (TG.N * Qn n ^ 2) :=
        div_le_div_of_nonneg_left hc_r_pos.le (mul_pos hN (pow_pos hQpos 2)) hden
      exact hdiv.trans hr_lb
    have hr_pos : 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2 t htJ
    have hr_inv : (TG.r i j t)⁻¹ ≤ TG.N / c_r := by
      have h1 := inv_anti₀ (div_pos hc_r_pos hN) hr_ge
      simpa [inv_div] using h1
    have hn_max : n ≤ nMax := by
      have hlog_le : Real.logb 2 (TG.qScale i j t)⁻¹ ≤ L / log2 := by
        have hinv_le : (TG.qScale i j t)⁻¹ ≤ TG.N ^ (1 / 3 : ℝ) := by
          have hge := TG.qScale_ge_N_neg_third hsim htJ
          have h1 := inv_anti₀ (Real.rpow_pos_of_pos hN _) hge
          rw [← Real.rpow_neg hN.le] at h1
          simpa using h1
        have hlogb_le : Real.log (TG.qScale i j t)⁻¹ / log2 ≤
            Real.log (TG.N ^ (1 / 3 : ℝ)) / log2 :=
          div_le_div_of_nonneg_right
            (Real.log_le_log (inv_pos.mpr hq0) hinv_le) hlog2.le
        have hlogb_eq : Real.log (TG.N ^ (1 / 3 : ℝ)) / log2 = (1 / 3) * L / log2 := by
          rw [Real.log_rpow hN]
        have hthird : (1 / 3) * L / log2 ≤ L / log2 := by
          rw [div_le_div_iff₀ hlog2 hlog2]
          nlinarith
        rw [Real.logb]
        exact hlogb_le.trans (by linarith)
      have hn_ceil : (n : ℝ) ≤ (Nat.ceil (L / log2) : ℝ) := hn_log.trans (hlog_le.trans (Nat.le_ceil _))
      have hn_nat : n ≤ Nat.ceil (L / log2) := Nat.cast_le.mp hn_ceil
      exact Nat.le_trans hn_nat (Nat.le_add_right _ 2)
    obtain ⟨m, hm_gt, hm_le, hm_log⟩ := exists_dyadic_shell hr_pos hr_le
    have hm_max : m ≤ mMax := by
      have hlog_le : Real.logb 2 (TG.r i j t)⁻¹ ≤ Real.log (TG.N / c_r) / log2 := by
        have hinv_le : (TG.r i j t)⁻¹ ≤ TG.N / c_r := hr_inv
        rw [Real.logb]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (inv_pos.mpr hr_pos) hinv_le) hlog2.le
      have hm_ceil : (m : ℝ) ≤ (Nat.ceil (Real.log (TG.N / c_r) / log2) : ℝ) :=
        hm_log.trans (hlog_le.trans (Nat.le_ceil _))
      have hm_nat : m ≤ Nat.ceil (Real.log (TG.N / c_r) / log2) := Nat.cast_le.mp hm_ceil
      exact Nat.le_trans hm_nat (Nat.le_add_right _ 2)
    refine ⟨(n, m), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn_max),
        Finset.mem_range.mpr (Nat.lt_succ_of_le hm_max)⟩
    · have hp_half : pm m / 2 = ((2 : ℝ) ^ (m + 1))⁻¹ := by
        unfold pm
        rw [pow_succ, mul_inv]
        ring
      refine ⟨ht, ?_, ?_, ?_, ?_⟩
      · simpa [hqE_eq t htJ] using hq_gt
      · simpa [hqE_eq t htJ] using hq_le_Q
      · simpa [hrE_eq t htJ, hp_half] using hm_gt
      · simpa [hrE_eq t htJ] using hm_le
  have hsmall_le : ∫ t in small, f t ≤ ∑ nm ∈ idx, ∫ t in piece nm, f t :=
    integral_le_sum_pieces hsmall_meas hsmall_int
      (fun t ht => hf0 t ht.1) idx piece hpiece_meas hpiece_sub hcover
  let B : ℝ := 2 * Cshell * (1 + (nMax + 1 : ℝ) * log2) ^ 2
  have hB_le : B ≤ 98 * Cshell * L ^ 2 := by
    have hterm : 1 + (nMax + 1 : ℝ) * log2 ≤ 7 * L := by
      have hlog2_le : log2 ≤ 1 := le_of_lt hlog2_lt
      nlinarith
    have hsq : (1 + (nMax + 1 : ℝ) * log2) ^ 2 ≤ (7 * L) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hterm 2
    have h49 : (7 * L) ^ 2 = 49 * L ^ 2 := by ring
    unfold B
    nlinarith [hCshell_pos.le, sq_nonneg L]
  have hpiece_le : ∀ nm ∈ idx, ∫ t in piece nm, f t ≤ B := by
    intro nm hnm
    let n := nm.1
    let m := nm.2
    have hn_lt : n < nMax + 1 := Finset.mem_range.mp (Finset.mem_product.mp hnm).1
    have hQpos : 0 < Qn n := by positivity
    have hQ1 : Qn n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hppos : 0 < pm m := by positivity
    have hpt : ∀ t ∈ piece nm, f t ≤
        (1 + |Real.log (Qn n)| + log2) ^ 2 * (2 * Qn n / pm m) := by
      intro t ht
      have htJ : t ∈ TG.J := ht.1.1
      have hq_gt : Qn n / 2 < TG.qScale i j t := by simpa [hqE_eq t htJ] using ht.2.1
      have hq_le : TG.qScale i j t ≤ Qn n := by simpa [hqE_eq t htJ] using ht.2.2.1
      have hr_gt : pm m / 2 < TG.r i j t := by simpa [hrE_eq t htJ] using ht.2.2.2.1
      have hr_pos : 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2 t htJ
      have hq_pos : 0 < TG.qScale i j t := TG.qScale_pos hsim htJ
      have hquot_pos : 0 < TG.qScale i j t / Qn n := div_pos hq_pos hQpos
      have hquot_le : TG.qScale i j t / Qn n ≤ 1 := (div_le_one hQpos).mpr hq_le
      have hlog_split : Real.log (TG.qScale i j t) =
          Real.log (Qn n) + Real.log (TG.qScale i j t / Qn n) := by
        rw [← Real.log_mul (ne_of_gt hQpos) (ne_of_gt hquot_pos), mul_div_cancel₀ _ (ne_of_gt hQpos)]
      have habs_add : |Real.log (TG.qScale i j t)| ≤
          |Real.log (Qn n)| + |Real.log (TG.qScale i j t / Qn n)| := by
        rw [hlog_split]
        exact abs_add_le _ _
      have habs_ratio : |Real.log (TG.qScale i j t / Qn n)| ≤ log2 := by
        have hlog_nonpos : Real.log (TG.qScale i j t / Qn n) ≤ 0 :=
          (Real.log_nonpos_iff hquot_pos.le).mpr hquot_le
        have hQq : Qn n / TG.qScale i j t ≤ 2 := by
          rw [div_le_iff₀ hq_pos]
          linarith
        have hlog : Real.log (Qn n / TG.qScale i j t) ≤ Real.log 2 :=
          Real.log_le_log (div_pos hQpos hq_pos) hQq
        have hid : |Real.log (TG.qScale i j t / Qn n)| = Real.log (Qn n / TG.qScale i j t) := by
          rw [abs_of_nonpos hlog_nonpos, ← Real.log_inv, inv_div]
        rw [hid]
        exact hlog
      have hsum_le : 1 + |Real.log (TG.qScale i j t)| ≤
          1 + |Real.log (Qn n)| + log2 := by linarith
      have hsq : (1 + |Real.log (TG.qScale i j t)|) ^ 2 ≤
          (1 + |Real.log (Qn n)| + log2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum_le 2
      have hqr : TG.qScale i j t / TG.r i j t ≤ 2 * Qn n / pm m := by
        have hinv : (TG.r i j t)⁻¹ ≤ 2 / pm m := by
          have hinv_le : (TG.r i j t)⁻¹ ≤ (pm m / 2)⁻¹ :=
            (inv_le_inv₀ hr_pos (div_pos hppos (by norm_num))).mpr hr_gt.le
          calc (TG.r i j t)⁻¹ ≤ (pm m / 2)⁻¹ := hinv_le
            _ = 2 / pm m := by field_simp [ne_of_gt hppos]
        calc TG.qScale i j t / TG.r i j t = TG.qScale i j t * (TG.r i j t)⁻¹ := by ring
          _ ≤ Qn n * (2 / pm m) :=
              mul_le_mul hq_le hinv (inv_nonneg.mpr hr_pos.le) hQpos.le
          _ = 2 * Qn n / pm m := by ring
      unfold f
      exact mul_le_mul hsq hqr (div_nonneg hq_pos.le hr_pos.le) (by positivity)
    have hvol : volume (piece nm) ≤ ENNReal.ofReal (Cshell * pm m / Qn n) := by
      have hsub : piece nm ⊆ {t ∈ TG.J |
          Qn n / 2 < TG.qScale i j t ∧ TG.qScale i j t ≤ Qn n ∧ TG.r i j t ≤ pm m} := by
        intro t ht
        have htJ : t ∈ TG.J := ht.1.1
        exact ⟨htJ, by simpa [hqE_eq t htJ] using ht.2.1,
          by simpa [hqE_eq t htJ] using ht.2.2.1,
          by simpa [hrE_eq t htJ] using ht.2.2.2.2⟩
      refine (measure_mono hsub).trans ?_
      exact hshell k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim (Qn n) hQpos hQ1 (pm m) hppos
    have hM : 0 ≤ (1 + |Real.log (Qn n)| + log2) ^ 2 * (2 * Qn n / pm m) := by positivity
    have hintM : IntegrableOn
        (fun _ => (1 + |Real.log (Qn n)| + log2) ^ 2 * (2 * Qn n / pm m)) (piece nm) :=
      integrableOn_const (hs := ne_of_lt (lt_of_le_of_lt hvol ENNReal.ofReal_lt_top))
    have hpiece_int : IntegrableOn f (piece nm) :=
      hf_int.mono_set (fun t ht => ht.1.1)
    have hmono := setIntegral_mono_on hpiece_int hintM (hpiece_meas nm hnm) hpt
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hreal : volume.real (piece nm) ≤ Cshell * pm m / Qn n := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
    have hmul : (1 + |Real.log (Qn n)| + log2) ^ 2 * (2 * Qn n / pm m) *
        volume.real (piece nm) ≤
        (1 + |Real.log (Qn n)| + log2) ^ 2 * (2 * Cshell) := by
      have hpre : (2 * Qn n / pm m) * (Cshell * pm m / Qn n) = 2 * Cshell := by
        field_simp [ne_of_gt hQpos, ne_of_gt hppos]
      have hvol_le := hreal
      have hnn : 0 ≤ (1 + |Real.log (Qn n)| + log2) ^ 2 := by positivity
      calc (1 + |Real.log (Qn n)| + log2) ^ 2 * (2 * Qn n / pm m) * volume.real (piece nm)
          ≤ (1 + |Real.log (Qn n)| + log2) ^ 2 * (2 * Qn n / pm m) *
              (Cshell * pm m / Qn n) := by
            gcongr
        _ = (1 + |Real.log (Qn n)| + log2) ^ 2 *
            ((2 * Qn n / pm m) * (Cshell * pm m / Qn n)) := by ring
        _ = (1 + |Real.log (Qn n)| + log2) ^ 2 * (2 * Cshell) := by rw [hpre]
    have habsQ : |Real.log (Qn n)| = (n : ℝ) * log2 := by
      unfold Qn
      rw [Real.log_inv, Real.log_pow, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlog2.le)]
    have hcoef : (1 + |Real.log (Qn n)| + log2) ^ 2 * (2 * Cshell) ≤ B := by
      have hn_le : (n : ℝ) + 1 ≤ (nMax + 1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn_lt
      have hlog_le : |Real.log (Qn n)| + log2 ≤ (nMax + 1 : ℝ) * log2 := by
        rw [habsQ]
        nlinarith
      have hbase : 1 + |Real.log (Qn n)| + log2 ≤ 1 + (nMax + 1 : ℝ) * log2 := by linarith
      have hsq := pow_le_pow_left₀ (by positivity) hbase 2
      unfold B
      nlinarith [hCshell_pos.le]
    linarith
  have hsum_piece : ∑ nm ∈ idx, ∫ t in piece nm, f t ≤ (idx.card : ℝ) * B := by
    have hle : ∑ nm ∈ idx, ∫ t in piece nm, f t ≤ ∑ _nm ∈ idx, B :=
      Finset.sum_le_sum fun nm hnm => hpiece_le nm hnm
    have hconst : ∑ _nm ∈ idx, B = (idx.card : ℝ) * B := by
      rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hcard : (idx.card : ℝ) ≤ 6 * (6 + lc / log2) * L ^ 2 := by
    have hcard_eq : idx.card = (nMax + 1) * (mMax + 1) := by
      simp [idx, Finset.card_product, Finset.card_range]
    rw [hcard_eq]
    push_cast
    have hmul : (nMax + 1 : ℝ) * (mMax + 1 : ℝ) ≤ (6 * L) * ((6 + lc / log2) * L) :=
      mul_le_mul hnMax hmMax (by positivity) (by nlinarith [hLgt])
    have hrew : (6 * L) * ((6 + lc / log2) * L) = 6 * (6 + lc / log2) * L ^ 2 := by ring
    exact hmul.trans hrew.le
  have hpieces : ∑ nm ∈ idx, ∫ t in piece nm, f t ≤
      588 * Cshell * (6 + lc / log2) * L ^ 4 := by
    have hcardB : (idx.card : ℝ) * B ≤
        (6 * (6 + lc / log2) * L ^ 2) * (98 * Cshell * L ^ 2) :=
      mul_le_mul hcard hB_le (by unfold B; positivity) (by positivity)
    have hrew : (6 * (6 + lc / log2) * L ^ 2) * (98 * Cshell * L ^ 2) =
        588 * Cshell * (6 + lc / log2) * L ^ 4 := by ring
    linarith
  have htot : ∫ t in TG.J, f t ≤ C * L ^ 4 := by
    calc ∫ t in TG.J, f t
        = (∫ t in large, f t) + ∫ t in small, f t := hsplit
      _ ≤ 4 * L ^ 4 + ∑ nm ∈ idx, ∫ t in piece nm, f t :=
          add_le_add hlarge_le hsmall_le
      _ ≤ 4 * L ^ 4 + 588 * Cshell * (6 + lc / log2) * L ^ 4 :=
          add_le_add le_rfl hpieces
      _ = C * L ^ 4 := by
          unfold C
          ring
  simpa [f, L] using htot

/-- If `r q ≥ b₀` on the whole interval, the block weight is at most its second moment
divided by the normalizing factor `A₀ log N`. -/
theorem totalWeight_rq_second_moment (k_star : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k),
        TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
        ∀ i j, TG.sim i j →
          ∀ T A₀ b0 : ℝ, 0 < T → 0 < A₀ → TG.t₁ ≤ T → 0 < b0 →
            (∀ t ∈ TG.J, b0 ≤ TG.r i j t * TG.qScale i j t) →
              totalWeight TG i j T A₀ * b0 ^ 2 ≤
                (1 / (A₀ * Real.log TG.N)) *
                  ((1 + (blockCount TG.N : ℝ)) / TG.N +
                    C * (Real.log TG.N) ^ 4 / TG.N) := by
  obtain ⟨C, hC, hmom⟩ := rq_moment_integral_le k_star L₀ G C₀ Emax hL₀ hG hC₀ hEmax
  refine ⟨C, hC.le, ?_⟩
  intro k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim T A₀ b0 hT hA hsT hb0 hclose
  have hN : 0 < TG.N := TG.hN
  have hL : 0 < Real.log TG.N := log_pos_of_three_le TG.hN3
  have hJ : TG.J = Icc 0 TG.t₁ := by simp [GroupSystem.J, TG.ht₀]
  have h0le : 0 ≤ TG.t₁ := by
    rw [← TG.ht₀]
    exact TG.ht
  let f : ℝ → ℝ := fun t =>
    (1 + |Real.log (TG.qScale i j t)|) ^ 2 * (TG.qScale i j t / TG.r i j t)
  have hmom' : ∫ t in TG.J, f t ≤ C * (Real.log TG.N) ^ 4 := by
    simpa [f] using hmom k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim
  let g : ℝ → ℝ := fun t =>
    (1 + |Real.log (TG.qScale i j t)|) ^ 2 / (TG.r i j t ^ 3 * TG.qScale i j t)
  have hr_cont : ContinuousOn (TG.r i j) TG.J := ((TG.hx_cont i).sub (TG.hx_cont j)).norm
  have hq_cont : ContinuousOn (TG.qScale i j) TG.J := TG.qScale_continuousOn hsim
  have hg_cont : ContinuousOn g TG.J := by
    refine ContinuousOn.div ?_ ((hr_cont.pow 3).mul hq_cont) ?_
    · exact (continuousOn_const.add
        ((hq_cont.log fun t ht => ne_of_gt (TG.qScale_pos hsim ht)).abs)).pow 2
    · intro t ht
      exact ne_of_gt (mul_pos (pow_pos (TG.hsep i j hsim.1 hsim.2 t ht) 3)
        (TG.qScale_pos hsim ht))
  have hg_cont' : ContinuousOn g (Icc 0 TG.t₁) := by
    simpa [hJ] using hg_cont
  have hpoint : ∀ t ∈ TG.J, g t * b0 ^ 2 ≤ f t := by
    intro t ht
    have hr : 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2 t ht
    have hq : 0 < TG.qScale i j t := TG.qScale_pos hsim ht
    have hsq : b0 ^ 2 ≤ (TG.r i j t * TG.qScale i j t) ^ 2 :=
      pow_le_pow_left₀ hb0.le (hclose t ht) 2
    have hmul : g t * b0 ^ 2 ≤ g t * (TG.r i j t * TG.qScale i j t) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hid : g t * (TG.r i j t * TG.qScale i j t) ^ 2 = f t := by
      unfold g f
      field_simp [hr.ne', hq.ne']
    exact hmul.trans_eq hid
  have hg_int : IntegrableOn g TG.J := hg_cont.integrableOn_compact isCompact_Icc
  have hf_int : IntegrableOn f TG.J := by
    have hc : ContinuousOn f TG.J := by
      unfold f
      refine ((continuousOn_const.add
        ((hq_cont.log fun t ht => ne_of_gt (TG.qScale_pos hsim ht)).abs)).pow 2).mul
        (hq_cont.div hr_cont fun t ht => ne_of_gt (TG.hsep i j hsim.1 hsim.2 t ht))
    exact hc.integrableOn_compact isCompact_Icc
  have hg_b : IntegrableOn (fun t => g t * b0 ^ 2) TG.J := hg_int.mul_const _
  have hmono : ∫ t in TG.J, g t * b0 ^ 2 ≤ ∫ t in TG.J, f t :=
    setIntegral_mono_on hg_b hf_int measurableSet_Icc hpoint
  rw [integral_mul_const] at hmono
  have hW : TG.W_int i j TG.J * b0 ^ 2 ≤ TG.N⁻¹ * ∫ t in TG.J, f t := by
    unfold W_int
    have hrew : (TG.N⁻¹ * ∫ t in TG.J, g t) * b0 ^ 2 =
        TG.N⁻¹ * (∫ t in TG.J, g t) * b0 ^ 2 := by ring
    rw [hrew]
    have hassoc : TG.N⁻¹ * (∫ t in TG.J, g t) * b0 ^ 2 =
        TG.N⁻¹ * ((∫ t in TG.J, g t) * b0 ^ 2) := by ring
    rw [hassoc]
    exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hN.le)
  have hW_mom : TG.W_int i j TG.J * b0 ^ 2 ≤ C * (Real.log TG.N) ^ 4 / TG.N := by
    refine hW.trans ?_
    rw [div_eq_mul_inv]
    calc TG.N⁻¹ * ∫ t in TG.J, f t ≤ TG.N⁻¹ * (C * (Real.log TG.N) ^ 4) :=
        mul_le_mul_of_nonneg_left hmom' (inv_nonneg.mpr hN.le)
      _ = C * (Real.log TG.N) ^ 4 * TG.N⁻¹ := by ring
  have hWsum : ∑ l ∈ Finset.Icc 1 (blockCount TG.N), TG.W_int i j (blockTrunc T TG.N TG.t₁ l) =
      TG.W_int i j TG.J := by
    unfold W_int
    rw [hJ, setIntegral_Icc_eq_sum_blockTrunc hT TG.hN3 h0le hsT hg_cont', Finset.mul_sum]
  have hℓ : 0 < blockLen T TG.N := blockLen_pos hT TG.hN3
  have hI_one : ∀ l ∈ Finset.Icc 1 (blockCount TG.N),
      (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ l) * b0 ^ 2 ≤ TG.N⁻¹ := by
    intro l hl
    have hsub : blockTrunc T TG.N TG.t₁ l ⊆ TG.J := by
      rw [hJ]
      exact blockTrunc_subset_Icc _ _ _ _
    have hmeas : MeasurableSet (blockTrunc T TG.N TG.t₁ l) :=
      blockTrunc_measurableSet _ _ _ _
    have hvol : volume (blockTrunc T TG.N TG.t₁ l) ≤ ENNReal.ofReal (blockLen T TG.N) := by
      have hset : blockTrunc T TG.N TG.t₁ l ⊆ blockSet T TG.N l := Set.inter_subset_left
      refine (measure_mono hset).trans ?_
      rw [blockSet, Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := Nat.cast_sub hl1
      rw [hcast]
      ring_nf
      linarith
    let dens : ℝ → ℝ := fun t => (TG.r i j t ^ 2)⁻¹ * b0 ^ 2
    have hdens : ∀ t ∈ blockTrunc T TG.N TG.t₁ l, dens t ≤ 1 := by
      intro t ht
      have htJ : t ∈ TG.J := hsub ht
      have hr : 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2 t htJ
      have hq : TG.qScale i j t ≤ 1 := TG.qScale_le_one i j t
      have hb : b0 ≤ TG.r i j t := by
        calc b0 ≤ TG.r i j t * TG.qScale i j t := hclose t htJ
          _ ≤ TG.r i j t * 1 := mul_le_mul_of_nonneg_left hq hr.le
          _ = TG.r i j t := mul_one _
      have hsq : b0 ^ 2 ≤ TG.r i j t ^ 2 := pow_le_pow_left₀ hb0.le hb 2
      unfold dens
      rw [mul_comm, ← div_eq_mul_inv, div_le_one (pow_pos hr 2)]
      exact hsq
    have hr2_cont : ContinuousOn (fun t => (TG.r i j t ^ 2)⁻¹) TG.J :=
      (hr_cont.pow 2).inv₀ fun t ht => pow_ne_zero 2 (ne_of_gt (TG.hsep i j hsim.1 hsim.2 t ht))
    have hdens_int : IntegrableOn dens (blockTrunc T TG.N TG.t₁ l) := by
      have hint : IntegrableOn (fun t => (TG.r i j t ^ 2)⁻¹) TG.J :=
        hr2_cont.integrableOn_compact isCompact_Icc
      exact (hint.mono_set hsub).mul_const _
    have hone_int : IntegrableOn (fun _ => (1 : ℝ)) (blockTrunc T TG.N TG.t₁ l) :=
      integrableOn_const (hs := ne_of_lt (lt_of_le_of_lt hvol ENNReal.ofReal_lt_top))
    have hint_le : ∫ t in blockTrunc T TG.N TG.t₁ l, dens t ≤
        volume.real (blockTrunc T TG.N TG.t₁ l) := by
      have hmono := setIntegral_mono_on hdens_int hone_int hmeas hdens
      rw [setIntegral_const, smul_eq_mul, mul_one] at hmono
      exact hmono
    have hreal : volume.real (blockTrunc T TG.N TG.t₁ l) ≤ blockLen T TG.N := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal hℓ.le hvol
    unfold I_int
    have hcalc : (blockLen T TG.N)⁻¹ * (TG.N⁻¹ * ∫ t in blockTrunc T TG.N TG.t₁ l,
        (TG.r i j t ^ 2)⁻¹) * b0 ^ 2 =
        (blockLen T TG.N)⁻¹ * TG.N⁻¹ *
          ∫ t in blockTrunc T TG.N TG.t₁ l, dens t := by
      unfold dens
      rw [integral_mul_const]
      ring
    rw [hcalc]
    calc (blockLen T TG.N)⁻¹ * TG.N⁻¹ * ∫ t in blockTrunc T TG.N TG.t₁ l, dens t
        ≤ (blockLen T TG.N)⁻¹ * TG.N⁻¹ * blockLen T TG.N := by
          gcongr
          exact hint_le.trans hreal
      _ = TG.N⁻¹ := by field_simp [ne_of_gt hℓ, ne_of_gt hN]
  have hinit_one : (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ * b0 ^ 2 ≤ TG.N⁻¹ := by
    have h0 : (0 : ℝ) ∈ TG.J := TG.zero_mem_J
    have hr : 0 < TG.r i j 0 := TG.hsep i j hsim.1 hsim.2 0 h0
    have hq : 0 < TG.qScale i j 0 := TG.qScale_pos hsim h0
    have hsq : b0 ^ 2 ≤ TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2 := by
      have h1 : b0 ^ 2 ≤ (TG.r i j 0 * TG.qScale i j 0) ^ 2 :=
        pow_le_pow_left₀ hb0.le (hclose 0 h0) 2
      simpa [mul_pow] using h1
    rw [mul_comm, ← div_eq_mul_inv]
    calc b0 ^ 2 / (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)
        ≤ (TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2) /
            (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2) := by
          gcongr
      _ = TG.N⁻¹ := by field_simp [hN.ne', hr.ne', hq.ne']
  let m : ℕ := blockCount TG.N
  have hm1 : 1 ≤ m := one_le_blockCount TG.hN3
  have hcard : (Finset.Icc 1 m).card = m := by
    rw [Nat.card_Icc]
    omega
  have hsumI : ∑ l ∈ Finset.Icc 1 m,
      (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ l) * b0 ^ 2 ≤
      (m : ℝ) / TG.N := by
    have hle : ∑ l ∈ Finset.Icc 1 m,
        (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ l) * b0 ^ 2 ≤
        ∑ _l ∈ Finset.Icc 1 m, TG.N⁻¹ :=
      Finset.sum_le_sum fun l hl => hI_one l hl
    have hconst : ∑ _l ∈ Finset.Icc 1 m, TG.N⁻¹ = (m : ℝ) / TG.N := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
    exact hle.trans_eq hconst
  have hsumInit : ∑ l ∈ Finset.Icc 1 m,
      ((if l = 1 then (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ else 0) * b0 ^ 2) ≤
      TG.N⁻¹ := by
    have hone : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩
    rw [Finset.sum_eq_single 1]
    · simpa using hinit_one
    · intro l _hl hl1
      rw [ite_eq_right hl1, zero_mul]
    · intro hnot
      exact (hnot hone).elim
  have hsumW : ∑ l ∈ Finset.Icc 1 m,
      TG.W_int i j (blockTrunc T TG.N TG.t₁ l) * b0 ^ 2 ≤
      C * (Real.log TG.N) ^ 4 / TG.N := by
    rw [← Finset.sum_mul, hWsum]
    exact hW_mom
  have hl0 : ∀ l ∈ Finset.Icc 1 m, l ≠ 0 := by
    intro l hl
    have h1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    omega
  have hbw : ∀ l ∈ Finset.Icc 1 m, blockWeight TG i j T A₀ l =
      (A₀ * Real.log TG.N)⁻¹ *
        ((if l = 1 then (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ else 0) +
          (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ l) +
          TG.W_int i j (blockTrunc T TG.N TG.t₁ l)) := by
    intro l hl
    unfold blockWeight
    rw [ite_eq_right (hl0 l hl)]
  have hinner : ∑ l ∈ Finset.Icc 1 m,
      ((if l = 1 then (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ else 0) +
        (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ l) +
        TG.W_int i j (blockTrunc T TG.N TG.t₁ l)) * b0 ^ 2 ≤
      (1 + (m : ℝ)) / TG.N + C * (Real.log TG.N) ^ 4 / TG.N := by
    have hsplit : ∑ l ∈ Finset.Icc 1 m,
        ((if l = 1 then (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ else 0) +
          (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ l) +
          TG.W_int i j (blockTrunc T TG.N TG.t₁ l)) * b0 ^ 2 =
        ∑ l ∈ Finset.Icc 1 m,
          ((if l = 1 then (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ else 0) * b0 ^ 2) +
        ∑ l ∈ Finset.Icc 1 m,
          ((blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ l) * b0 ^ 2) +
        ∑ l ∈ Finset.Icc 1 m,
          (TG.W_int i j (blockTrunc T TG.N TG.t₁ l) * b0 ^ 2) := by
      have hpoint : ∀ l,
          ((if l = 1 then (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ else 0) +
              (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ l) +
              TG.W_int i j (blockTrunc T TG.N TG.t₁ l)) * b0 ^ 2 =
            ((if l = 1 then (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ else 0) * b0 ^ 2) +
            ((blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ l) * b0 ^ 2) +
            (TG.W_int i j (blockTrunc T TG.N TG.t₁ l) * b0 ^ 2) := by
        intro l
        ring
      rw [Finset.sum_congr rfl fun l _ => hpoint l, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsplit]
    have h12 : TG.N⁻¹ + (m : ℝ) / TG.N = (1 + (m : ℝ)) / TG.N := by
      ring
    linarith [hsumInit, hsumI, hsumW]
  have hpos : 0 ≤ (A₀ * Real.log TG.N)⁻¹ := inv_nonneg.mpr (mul_pos hA hL).le
  calc totalWeight TG i j T A₀ * b0 ^ 2
      = ∑ l ∈ Finset.Icc 1 m, blockWeight TG i j T A₀ l * b0 ^ 2 := by
        unfold totalWeight
        rw [Finset.sum_mul]
    _ = (A₀ * Real.log TG.N)⁻¹ * ∑ l ∈ Finset.Icc 1 m,
        ((if l = 1 then (TG.N * TG.r i j 0 ^ 2 * TG.qScale i j 0 ^ 2)⁻¹ else 0) +
          (blockLen T TG.N)⁻¹ * TG.I_int i j (blockTrunc T TG.N TG.t₁ l) +
          TG.W_int i j (blockTrunc T TG.N TG.t₁ l)) * b0 ^ 2 := by
        rw [Finset.sum_congr rfl fun l hl => by rw [hbw l hl, mul_assoc]]
        rw [← Finset.mul_sum]
    _ ≤ (A₀ * Real.log TG.N)⁻¹ *
        ((1 + (m : ℝ)) / TG.N + C * (Real.log TG.N) ^ 4 / TG.N) :=
        mul_le_mul_of_nonneg_left hinner hpos
    _ = (1 / (A₀ * Real.log TG.N)) *
        ((1 + (blockCount TG.N : ℝ)) / TG.N + C * (Real.log TG.N) ^ 4 / TG.N) := by
        simp [m, one_div]

end TestGroup
end Section1
end CoulombR3
