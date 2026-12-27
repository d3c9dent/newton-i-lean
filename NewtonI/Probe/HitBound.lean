import NewtonI.Probe.Variables
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeConcentration.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

open CoulombR3.Section1.Prob
private lemma probeSumRangeTwoPow (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ) ^ k = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

lemma probeSumRangeHalfPow (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [h]
  have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
  linarith

private lemma probeShellQ_inv (k : ℕ) :
    (probeShellQ k)⁻¹ = (2 : ℝ) ^ k := by
  unfold probeShellQ
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_inv]

private lemma probeShellK_le_inv_sqrt {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    (probeShellK R : ℝ) ≤ 1 / Real.sqrt R := by
  have hsqrtpos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hinv : (probeShellQ (probeShellK R))⁻¹ ≤ (Real.sqrt R)⁻¹ :=
    inv_anti₀ hsqrtpos (probeShellK_Q_ge hR0 hR1)
  rw [probeShellQ_inv] at hinv
  rw [← one_div] at hinv
  have hcast : (probeShellK R : ℝ) ≤ (2 : ℝ) ^ (probeShellK R) := by
    have hnat : probeShellK R ≤ 2 ^ probeShellK R := (Nat.lt_two_pow_self).le
    exact_mod_cast hnat
  exact hcast.trans hinv

private lemma two_pow_probeShellK_le {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    (2 : ℝ) ^ (probeShellK R) ≤ 1 / Real.sqrt R := by
  have hsqrtpos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hinv : (probeShellQ (probeShellK R))⁻¹ ≤ (Real.sqrt R)⁻¹ :=
    inv_anti₀ hsqrtpos (probeShellK_Q_ge hR0 hR1)
  rw [probeShellQ_inv, ← one_div] at hinv
  exact hinv

/-- **The hitting probability is `O(R^2 h)`.**  This is the sum of the grid estimate `(eq:grid)`
over the dyadic shells `Q = 2^{-k}` covering `b ∈ [√R, 1]`.  It controls the first component of
the Step 2 random vector. -/
lemma pull_probeHit20_probability_le (B : NewtonBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : NewtonSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 / 4 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        2 * (R * (Real.log (N : ℝ)) ^ 2) ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : Net.TestGroup k) (i : Fin k),
          IsPullMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          S.P.real {ω : Ω | ∃ t ∈ Icc a b,
              probeR (TG.x i) (fun u => S.Y j u ω) t ≤
                20 * probeD R (TG.v i) (fun u => S.U j u ω) t} ≤
            C * R ^ 2 * probeH N := by

  obtain ⟨Cgrid,hCgrid_pos,hgrid⟩ := pull_grid B k_star
  refine ⟨Cgrid * 64000 * 10,by positivity,?_⟩
  intro N hN Ω _ S R s hR0 hRle hRlow hRL2 h0s hsB k TG i hIs j a b h0a hab hbs hlen
  have hR1 : R ≤ 1 := by linarith
  have hRL : R * (Real.log (N:ℝ)) ^ 2 ≤ Real.sqrt R := by linarith [Real.sqrt_nonneg R]
  let W := probeH N / Real.sqrt R + 2
  have hW : 0 ≤ W := by have h := probeH_pos (by omega : 1 < N); unfold W; positivity
  have hNge1 : 1 < N := by omega
  have : IsProbabilityMeasure S.P := S.hP
  have hsqrtpos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hLge1 : 1 ≤ Real.log (N : ℝ) := by
    have hExp : Real.exp 1 < (N : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have hN' : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact le_of_lt ((Real.lt_log_iff_exp_lt (show (0 : ℝ) < (N : ℝ) by positivity)).mpr hExp)
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hLge1
  have hsqrt_le_h : Real.sqrt R ≤ probeH N := by
    have h1 : Real.sqrt R * (Real.log (N : ℝ)) ^ 2 ≤ 1 := by
      have h2 : (Real.sqrt R * (Real.log (N : ℝ)) ^ 2) * Real.sqrt R ≤
          1 * Real.sqrt R := by
        calc (Real.sqrt R * (Real.log (N : ℝ)) ^ 2) * Real.sqrt R =
              (Real.sqrt R * Real.sqrt R) * (Real.log (N : ℝ)) ^ 2 := by ring
          _ = R * (Real.log (N : ℝ)) ^ 2 := by rw [Real.mul_self_sqrt hR0.le]
          _ ≤ Real.sqrt R := hRL
          _ = 1 * Real.sqrt R := by ring
      exact le_of_mul_le_mul_right h2 hsqrtpos
    have hsqrt_le_inv : Real.sqrt R ≤ 1 / (Real.log (N : ℝ)) ^ 2 :=
      (le_div_iff₀ (pow_pos hLpos 2)).mpr h1
    have hpow_le : (Real.log (N : ℝ)) ^ (4 / 5 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le hLge1 (show (4 / 5 : ℝ) ≤ 2 by norm_num)
      simpa [Real.rpow_two] using h
    have h_inv_le : 1 / (Real.log (N : ℝ)) ^ 2 ≤ probeH N := by
      have h1' : ((Real.log (N : ℝ)) ^ 2)⁻¹ ≤
          ((Real.log (N : ℝ)) ^ (4 / 5 : ℝ))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hLpos _) hpow_le
      have h2' : ((Real.log (N : ℝ)) ^ (4 / 5 : ℝ))⁻¹ = probeH N := by
        unfold probeH probeLog
        rw [Real.rpow_neg hLpos.le]
      simpa [one_div, h2'] using h1'
    exact hsqrt_le_inv.trans h_inv_le
  have hh_le_one : probeH N ≤ 1 := by
    unfold probeH
    have h := Real.rpow_le_rpow_of_exponent_le hLge1
      (show (-(4 / 5 : ℝ)) ≤ 0 by norm_num)
    simpa [probeLog] using h
  have hR_le_h : R ≤ probeH N := by
    calc R = (Real.sqrt R) ^ 2 := (Real.sq_sqrt hR0.le).symm
      _ ≤ (probeH N) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg R) hsqrt_le_h 2
      _ ≤ probeH N := by nlinarith [probeH_pos hNge1, hh_le_one]
  have hQK_ge := probeShellK_Q_ge hR0 hR1
  have hQKsucc_lt := probeShellK_Q_succ_lt hR0 hR1
  have hcover := probeShell_cover hR0 hR1
  let Hk : ℕ → Set Ω := fun k => {ω : Ω | ∃ t ∈ Icc a b,
      probeShellQ (k + 1) < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
      probeB R (TG.v i) (fun u => S.U j u ω) t ≤ probeShellQ k ∧
      probeR (TG.x i) (fun u => S.Y j u ω) t ≤ 40 * R / probeShellQ k}
  have hsub : {ω : Ω | ∃ t ∈ Icc a b,
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤
          20 * probeD R (TG.v i) (fun u => S.U j u ω) t} ⊆
      ⋃ k ∈ Finset.range (probeShellK R + 1), Hk k := by
    intro ω hω
    obtain ⟨t, ht, hr⟩ := hω
    have hbt_ge : Real.sqrt R ≤
        probeB R (TG.v i) (fun u => S.U j u ω) t :=
      probeB_ge_sqrt hR1 (TG.v i) (fun u => S.U j u ω) t
    have hbt_le : probeB R (TG.v i) (fun u => S.U j u ω) t ≤ 1 :=
      probeB_le_one R (TG.v i) (fun u => S.U j u ω) t
    obtain ⟨k, hkK, hQlt, hQge⟩ := hcover _ ⟨hbt_ge, hbt_le⟩
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le hkK), ?_⟩⟩
    refine ⟨t, ht, hQlt, hQge, ?_⟩
    have hd : probeD R (TG.v i) (fun u => S.U j u ω) t =
        R / probeB R (TG.v i) (fun u => S.U j u ω) t := rfl
    rw [hd] at hr
    have hbtpos := probeB_pos hR0 (TG.v i) (fun u => S.U j u ω) t
    have hineq : 20 * (R / probeB R (TG.v i) (fun u => S.U j u ω) t) ≤
        40 * R / probeShellQ k := by
      have hRdiv : R / probeB R (TG.v i) (fun u => S.U j u ω) t ≤
          2 * R / probeShellQ k := by
        have hQhalf : probeShellQ k / 2 <
            probeB R (TG.v i) (fun u => S.U j u ω) t := by
          rwa [probeShellQ_succ] at hQlt
        rw [div_le_div_iff₀ hbtpos (probeShellQ_pos k)]
        nlinarith [hQhalf, hR0]
      have h10 := mul_le_mul_of_nonneg_left hRdiv (by norm_num : (0 : ℝ) ≤ 20)
      calc 20 * (R / probeB R (TG.v i) (fun u => S.U j u ω) t)
          ≤ 20 * (2 * R / probeShellQ k) := h10
        _ = 40 * R / probeShellQ k := by ring
    exact le_trans hr hineq
  have hHk_le : ∀ k ∈ Finset.range (probeShellK R + 1),
      S.P.real (Hk k) ≤
        Cgrid * (1 + W * (probeShellQ k)⁻¹ +
            probeH N * probeShellQ k / (40 * R / probeShellQ k)) *
          (probeShellQ k) ^ 3 * (40 * R / probeShellQ k) ^ 3 := by
    intro k hk
    have hkK : k ≤ probeShellK R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hQk_ge : Real.sqrt R ≤ probeShellQ k := by
      refine hQK_ge.trans ?_
      unfold probeShellQ
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkK
    have hRQ : R * (Real.log (N : ℝ)) ^ 2 ≤ probeShellQ k := hRL.trans hQk_ge
    have hQpos := probeShellQ_pos k
    have hQle1 := probeShellQ_le_one k
    have hp_pos : 0 < 40 * R / probeShellQ k := by positivity
    have hset : Hk k = {ω : Ω | ∃ t ∈ Icc a b,
        probeShellQ k / 2 < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
        probeB R (TG.v i) (fun u => S.U j u ω) t ≤ probeShellQ k ∧
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤ 40 * R / probeShellQ k} := by
      ext ω
      constructor
      · rintro ⟨t, ht, hlt, hle, hr⟩
        exact ⟨t, ht, by rwa [probeShellQ_succ] at hlt, hle, hr⟩
      · rintro ⟨t, ht, hlt, hle, hr⟩
        exact ⟨t, ht, by rwa [probeShellQ_succ], hle, hr⟩
    rw [hset]

    have hpn : (N:ℝ)⁻¹ ≤ 40 * R / probeShellQ k := by
      have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      rw [← Real.rpow_neg_one]
      apply (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (-1:ℝ) ≤ -(1/2:ℝ))).trans
      apply hRlow.trans
      rw [le_div_iff₀ hQpos]
      linarith [mul_le_of_le_one_right hR0.le hQle1]
    exact hgrid hN S R s hR0 hR1 h0s hsB hRlow TG i hIs j a b h0a hab hbs hlen
      hQpos hQle1 hRQ hp_pos hpn
  have hsum_le : S.P.real {ω : Ω | ∃ t ∈ Icc a b,
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤
          20 * probeD R (TG.v i) (fun u => S.U j u ω) t} ≤
      ∑ k ∈ Finset.range (probeShellK R + 1),
        Cgrid * (1 + W * (probeShellQ k)⁻¹ +
            probeH N * probeShellQ k / (40 * R / probeShellQ k)) *
          (probeShellQ k) ^ 3 * (40 * R / probeShellQ k) ^ 3 := by
    calc S.P.real {ω : Ω | ∃ t ∈ Icc a b,
          probeR (TG.x i) (fun u => S.Y j u ω) t ≤
            20 * probeD R (TG.v i) (fun u => S.U j u ω) t}
        ≤ S.P.real (⋃ k ∈ Finset.range (probeShellK R + 1), Hk k) :=
          measureReal_mono (μ := S.P) hsub (measure_ne_top S.P _)
      _ ≤ ∑ k ∈ Finset.range (probeShellK R + 1), S.P.real (Hk k) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ _ := Finset.sum_le_sum hHk_le
  have hterm : ∀ k : ℕ,
      Cgrid * (1 + W * (probeShellQ k)⁻¹ +
          probeH N * probeShellQ k / (40 * R / probeShellQ k)) *
        (probeShellQ k) ^ 3 * (40 * R / probeShellQ k) ^ 3 =
      Cgrid * 64000 * R ^ 3 *
        (1 + W * (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (40 * R)) := by
    intro k
    have hQpos := probeShellQ_pos k
    have hcube : (probeShellQ k) ^ 3 * (40 * R / probeShellQ k) ^ 3 = 64000 * R ^ 3 := by
      field_simp [ne_of_gt hQpos]
      ring
    have hratio : probeH N * probeShellQ k / (40 * R / probeShellQ k) =
        probeH N * (probeShellQ k) ^ 2 / (40 * R) := by
      field_simp [ne_of_gt hQpos, ne_of_gt hR0]
    rw [hratio]
    calc Cgrid * (1 + W * (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (40 * R)) *
          (probeShellQ k) ^ 3 * (40 * R / probeShellQ k) ^ 3
        = Cgrid * (1 + W * (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (40 * R)) *
            ((probeShellQ k) ^ 3 * (40 * R / probeShellQ k) ^ 3) := by ring
      _ = Cgrid * (1 + W * (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (40 * R)) *
            (64000 * R ^ 3) := by rw [hcube]
      _ = Cgrid * 64000 * R ^ 3 *
            (1 + W * (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (40 * R)) := by ring
  have hsum_bound : ∑ k ∈ Finset.range (probeShellK R + 1),
        (1 + W * (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (40 * R))

      ≤ 10 * probeH N / R := by
    have hsum_one : ∑ k ∈ Finset.range (probeShellK R + 1), (1 : ℝ) =
        (probeShellK R : ℝ) + 1 := by simp
    have hsum_inv : ∑ k ∈ Finset.range (probeShellK R + 1),
        (probeShellQ k)⁻¹ ≤ 2 / Real.sqrt R := by
      simp_rw [probeShellQ_inv]
      rw [probeSumRangeTwoPow]
      have h2K := two_pow_probeShellK_le hR0 hR1
      have hpow : (2 : ℝ) ^ (probeShellK R + 1) =
          2 * (2 : ℝ) ^ (probeShellK R) := by rw [pow_succ]; ring
      rw [hpow]
      have h2K' : 2 * (2 : ℝ) ^ (probeShellK R) ≤ 2 / Real.sqrt R := by
        calc 2 * (2 : ℝ) ^ (probeShellK R) ≤ 2 * (1 / Real.sqrt R) := by gcongr
          _ = 2 / Real.sqrt R := by ring
      linarith
    have hsum_sq : ∑ k ∈ Finset.range (probeShellK R + 1),
        (probeShellQ k) ^ 2 ≤ 2 := by
      calc ∑ k ∈ Finset.range (probeShellK R + 1), (probeShellQ k) ^ 2
          ≤ ∑ k ∈ Finset.range (probeShellK R + 1), probeShellQ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [sq]
            exact mul_le_of_le_one_right (probeShellQ_pos k).le (probeShellQ_le_one k)
        _ ≤ 2 := probeSumRangeHalfPow (probeShellK R + 1)

    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hsum_one,← Finset.mul_sum]
    have eq :
        (∑ k ∈ Finset.range (probeShellK R+1), probeH N*(probeShellQ k)^2 / (40*R)) =
          probeH N / (40*R)*(∑ k ∈ Finset.range (probeShellK R+1), (probeShellQ k)^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [eq]
    have hh := probeH_pos hNge1
    apply le_trans (add_le_add (add_le_add (add_le_add (probeShellK_le_inv_sqrt hR0 hR1) (le_refl (1:ℝ)))
      (mul_le_mul_of_nonneg_left hsum_inv hW))
      (mul_le_mul_of_nonneg_left hsum_sq (by positivity)))
    have halg : 1 / Real.sqrt R + 1 + W * (2 / Real.sqrt R) + probeH N / (40 * R) * 2 =
        (5 * Real.sqrt R + R + (2+1/20)*probeH N)/R := by
      unfold W
      field_simp
      nlinarith [Real.sq_sqrt hR0.le, congrArg (fun x => x * Real.sqrt R) (Real.sq_sqrt hR0.le)]
    rw [halg]
    exact div_le_div_of_nonneg_right (by linarith) hR0.le
  calc S.P.real {ω : Ω | ∃ t ∈ Icc a b,
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤
          20 * probeD R (TG.v i) (fun u => S.U j u ω) t}
      ≤ ∑ k ∈ Finset.range (probeShellK R + 1),
          Cgrid * (1 + W * (probeShellQ k)⁻¹ +
              probeH N * probeShellQ k / (40 * R / probeShellQ k)) *
            (probeShellQ k) ^ 3 * (40 * R / probeShellQ k) ^ 3 := hsum_le
    _ = Cgrid * 64000 * R ^ 3 * ∑ k ∈ Finset.range (probeShellK R + 1),
          (1 + W * (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (40 * R)) := by
        simp_rw [hterm, ← Finset.mul_sum]

    _ ≤ Cgrid * 64000 * R ^ 3 * (10 * probeH N / R) :=
      mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = Cgrid * 64000 * 10 * R ^ 2 * probeH N := by field_simp

end NewtonI
