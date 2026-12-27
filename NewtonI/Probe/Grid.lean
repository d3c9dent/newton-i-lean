import NewtonI.Probe.Step
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeGrid.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

theorem pull_grid (B : NewtonBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (S : NewtonSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 → 0 ≤ s → s ≤ B.T →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        ∀ {k : ℕ} (TG : Net.TestGroup k) (i : Fin k),
          IsPullMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s →
          b - a ≤ 2 * probeH N →
          ∀ {Q p : ℝ}, 0 < Q → Q ≤ 1 →
          R * (Real.log (N : ℝ)) ^ 2 ≤ Q → 0 < p → (N:ℝ)⁻¹ ≤ p →
          S.P.real {ω : Ω | ∃ t ∈ Icc a b,
              Q / 2 < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
              probeB R (TG.v i) (fun u => S.U j u ω) t ≤ Q ∧
              probeR (TG.x i) (fun u => S.Y j u ω) t ≤ p}
            ≤ C * (1 + (probeH N / Real.sqrt R + 2) * Q⁻¹ + probeH N * Q / p) * Q ^ 3 * p ^ 3 := by

  let C_ap : ℝ := 2*probeCap k_star
  have hCap_pos : 0 < C_ap := mul_pos (by norm_num) (probeCap_pos _)
  let C_U : ℝ := B.C0 + B.Emax
  let C_rel : ℝ := C_ap + C_U + B.Emax + 4
  let C_r : ℝ := C_ap + C_U + B.Emax + 5
  let Kden : ℝ := B.Cf * ((4 * Real.pi / 3) ^ 2) * C_r ^ 3 * C_rel ^ 3
  let C : ℝ := (3) * Kden
  have hCU_pos : 0 < C_U := by
    dsimp [C_U]
    linarith [B.hC0, B.hEmax]
  have hCrel_pos : 0 < C_rel := by
    dsimp [C_rel]
    linarith [hCap_pos, hCU_pos, B.hEmax]
  have hCr_pos : 0 < C_r := by
    dsimp [C_r]
    linarith [hCap_pos, hCU_pos, B.hEmax]
  have hKden_pos : 0 < Kden := by
    dsimp [Kden]
    have hpi : (0 : ℝ) < (4 * Real.pi / 3) ^ 2 := by positivity
    exact mul_pos (mul_pos (mul_pos B.hCf hpi) (pow_pos hCr_pos 3)) (pow_pos hCrel_pos 3)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact mul_pos (by linarith) hKden_pos
  refine ⟨C, hC_pos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 h0s hsB hRlower k TG i hIs j a b h0a hab hbs hlen2 Q p
    hQpos hQle1 hRQ hp

    hpn
  rcases hIs with ⟨hk,hTN,hTt,info,hgpert⟩
  have hJ_eq : TG.J = Icc 0 s := by
    simp [Net.GroupSystem.J, TG.ht₀, hTt]
  have hCap_nn : 0 ≤ C_ap := hCap_pos.le
  have hCU_nn : 0 ≤ C_U := hCU_pos.le

  let W := probeH N / Real.sqrt R
  have hW : 0 ≤ W := div_nonneg (probeH_pos (by omega : 1 < N)).le (Real.sqrt_nonneg _)
  have hvarTotal := info.variation
  have hg : ∀ t ∈ Icc 0 s, ‖TG.g i t‖ ≤ R * (Real.log (TG.Z : ℝ)) ^ 2 := by
    intro t ht
    have htJ : t ∈ TG.J := by rwa [hJ_eq]
    have h := hgpert i t htJ
    have hN_eq : (N : ℝ) = TG.Z := hTN.symm
    simpa [hN_eq] using h
  have hRQ' : R * (Real.log (TG.Z : ℝ)) ^ 2 ≤ Q := by
    have hN_eq : (N : ℝ) = TG.Z := hTN.symm
    simpa [hN_eq] using hRQ
  -- `h = (log N)^{-4/5} ≤ 1`
  let h : ℝ := probeH N
  have hh_pos : 0 < h := probeH_pos (by omega : 1 < N)
  have hh_nn : 0 ≤ h := hh_pos.le
  have hlog_ge_one : 1 ≤ Real.log (N : ℝ) := by
    have hN256 : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
      have hpow : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      rw [hpow, Real.log_pow]
      norm_num
    have h1 : Real.log (256 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) hN256
    have h2 : 1 ≤ Real.log (256 : ℝ) := by
      rw [hlog256]
      have := Real.log_two_gt_d9
      nlinarith
    exact h2.trans h1
  have hh_le_one : h ≤ 1 := by
    dsimp [h, probeH]
    exact Real.rpow_le_one_of_one_le_of_nonpos hlog_ge_one (by norm_num)
  -- the support event
  let A : Set Ω := {ω | ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0}
  have hA_zero : S.P Aᶜ = 0 := by
    have hAeq : Aᶜ = {ω : Ω | ¬ (‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0)} := by
      ext ω
      simp [A]
    rw [hAeq]
    exact pull_measure_support_compl_zero (B := B) S j
  have hA_real_zero : S.P.real Aᶜ = 0 := by
    rw [measureReal_def, hA_zero]
    simp
  -- the partition
  let L : ℝ := min Q (p / Q)
  have hLpos : 0 < L := lt_min hQpos (div_pos hp hQpos)
  let w : ℝ → ℝ := fun t => ‖TG.uDeriv i t‖
  have hw_int0 : IntervalIntegrable (fun t => TG.uDeriv i t) volume (0 : ℝ) s := by
    simpa [TG.ht₀, hTt] using TG.uDeriv_intervalIntegrable i
  have hw_int_ab : IntervalIntegrable w volume a b := by
    refine (hw_int0.norm).mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le h0s]
    exact Icc_subset_Icc h0a hbs
  have hw_nonneg : ∀ t ∈ Icc a b, 0 ≤ w t := fun t _ => norm_nonneg _
  have hwM : ∫ t in a..b, w t ≤ W := by
    have h1 : ∫ t in a..b, w t ≤ ∫ t in (0 : ℝ)..s, w t := by
      refine intervalIntegral.integral_mono_interval h0a hab hbs ?_ ?_
      · exact Filter.Eventually.of_forall fun t => norm_nonneg _
      · exact hw_int0.norm
    exact h1.trans hvarTotal
  obtain ⟨m, sPart, hm_pos, hs0, hslast, hsmono, hslength, hsint, hcount⟩ :=
    exists_grid_partition hab hLpos hQpos hW hw_int_ab hw_nonneg hwM
  have hs_mono : Monotone sPart := (Fin.monotone_iff_le_succ).mpr hsmono
  -- count bound
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab

  have hcount2 : (m:ℝ) ≤ 3 * (1 + (W+2) * Q⁻¹ + h * Q / p) := by
    have hba_div : (b - a) / L ≤ (b - a) / Q + (b - a) * Q / p := by
      dsimp [L]
      rcases le_total Q (p / Q) with hQP | hPQ
      · rw [min_eq_left hQP]
        have h1 : 0 ≤ (b - a) * Q / p :=
          div_nonneg (mul_nonneg hba_nn hQpos.le) hp.le
        linarith
      · rw [min_eq_right hPQ]
        have h1 : (b - a) / (p / Q) = (b - a) * Q / p := by
          field_simp
        rw [h1]
        have h2 : 0 ≤ (b - a) / Q := div_nonneg hba_nn hQpos.le
        linarith
    have hba_div2 : (b - a) / L ≤ 2 / Q + 2 * (h * Q / p) := by
      calc (b - a) / L ≤ (b - a) / Q + (b - a) * Q / p := hba_div
        _ ≤ 2 * h / Q + 2 * h * Q / p := by
            have h1 : (b - a) / Q ≤ 2 * h / Q := by gcongr
            have h2 : (b - a) * Q / p ≤ 2 * h * Q / p := by gcongr
            linarith
        _ ≤ 2 / Q + 2 * (h * Q / p) := by
            have hdiv : 2 * h / Q ≤ 2 / Q := by
              apply div_le_div_of_nonneg_right _ hQpos.le
              linarith
            have heq : 2 * h * Q / p = 2 * (h * Q / p) := by ring
            rw [heq]
            linarith

    have hpos : 0 ≤ h*Q/p := by positivity
    have hnn : 0 ≤ W/Q := by positivity
    have hqnn : 0 ≤ 2/Q := by positivity
    rw [← div_eq_mul_inv,add_div]
    linarith only [hpos,hnn,hqnn,hcount,hba_div2]
  -- left-endpoint events
  let F : Fin m → Set Ω := fun r =>
    {ω | probeR (TG.x i) (fun u => S.Y j u ω) (sPart r.castSucc) ≤ C_r * p ∧
      ‖(if Q < 1 then TG.v i (sPart r.castSucc) else 0) - S.U j (sPart r.castSucc) ω‖ ≤ C_rel * Q}
  let E : Set Ω := {ω | ∃ t ∈ Icc a b,
      Q / 2 < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
      probeB R (TG.v i) (fun u => S.U j u ω) t ≤ Q ∧
      probeR (TG.x i) (fun u => S.Y j u ω) t ≤ p}
  have hs_mem : ∀ idx : Fin (m + 1), sPart idx ∈ Icc a b := by
    intro idx
    constructor
    · have h := hs_mono (Fin.zero_le idx)
      simpa [hs0] using h
    · have h := hs_mono (Fin.le_last idx)
      simpa [hslast] using h
  -- the deterministic covering of `E ∩ A` by the left-endpoint events
  have hE_sub : E ∩ A ⊆ ⋃ r : Fin m, F r := by
    intro ω hω
    have hE : ∃ t ∈ Icc a b,
        Q / 2 < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
        probeB R (TG.v i) (fun u => S.U j u ω) t ≤ Q ∧
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤ p := by
      simpa [E] using hω.1
    have hA : ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0 := by
      simpa [A] using hω.2
    rcases hE with ⟨tstar, htstar_ab, hQ2lt, hQle, hr⟩
    obtain ⟨r, hr_mem⟩ := exists_piece_of_partition hm_pos hs0 hslast htstar_ab
    have hα_mem : sPart r.castSucc ∈ Icc a b := hs_mem r.castSucc
    have hβ_mem : sPart r.succ ∈ Icc a b := hs_mem r.succ
    have hαβ : sPart r.castSucc ≤ sPart r.succ := hsmono r
    have hsub : Icc (sPart r.castSucc) (sPart r.succ) ⊆ Icc 0 s := by
      intro u hu
      exact ⟨h0a.trans (hα_mem.1.trans hu.1),
        hu.2.trans (hβ_mem.2.trans hbs)⟩
    let Yfun : ℝ → R3 := fun t => S.Y j t ω
    let Ufun : ℝ → R3 := fun t => S.U j t ω
    have hU_cont : ContinuousOn Ufun (Icc 0 s) :=
      (S.continuousOn_U j ω).mono (Icc_subset_Icc le_rfl hsB)
    have hY_int : ∀ x ∈ Icc 0 s, ∀ y ∈ Icc 0 s, Yfun y - Yfun x = ∫ t in x..y, Ufun t := by
      intro x hx y hy
      exact pull_characteristic_Y_sub S j ω ⟨hx.1, hx.2.trans hsB⟩ ⟨hy.1, hy.2.trans hsB⟩
    have hU_int : ∀ x ∈ Icc 0 s, ∀ y ∈ Icc 0 s, Ufun y - Ufun x =
        ∫ t in x..y, B.E t (Yfun t) := by
      intro x hx y hy
      exact pull_characteristic_U_sub S j ω ⟨hx.1, hx.2.trans hsB⟩ ⟨hy.1, hy.2.trans hsB⟩
    have hUbound : ∀ t ∈ Icc 0 s, ‖Ufun t‖ ≤ C_U := by
      intro t ht
      have htT : t ∈ Icc (0 : ℝ) B.T := ⟨ht.1, ht.2.trans hsB⟩
      have hZ2_le : ‖(S.Z j ω).2‖ ≤ B.C0 := by
        have h1 : 0 ≤ ‖(S.Z j ω).1‖ := norm_nonneg _
        linarith
      have hU_eq : Ufun t = (S.Z j ω).2 + ∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω) := by
        have hsubu := S.U_sub j ω htT
        calc Ufun t = (S.Z j ω).2 + (Ufun t - (S.Z j ω).2) := by abel
          _ = (S.Z j ω).2 + ∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω) := by rw [hsubu]
      have hint_le : ‖∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω)‖ ≤ B.Emax * t := by
        have hle : ‖∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω)‖ ≤ B.Emax * |t - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
          intro u hu
          have hu1 : u ∈ uIcc (0 : ℝ) t := Set.uIoc_subset_uIcc hu
          have hu2 : u ∈ Icc (0 : ℝ) t := by simpa [uIcc_of_le ht.1] using hu1
          have huT : u ∈ Icc (0 : ℝ) B.T := ⟨hu2.1, hu2.2.trans (ht.2.trans hsB)⟩
          exact B.hE_bound u huT (S.Y j u ω)
        rw [sub_zero, abs_of_nonneg ht.1] at hle
        exact hle
      calc ‖Ufun t‖ = ‖(S.Z j ω).2 + ∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω)‖ := by
            rw [hU_eq]
        _ ≤ ‖(S.Z j ω).2‖ + ‖∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω)‖ := norm_add_le _ _
        _ ≤ B.C0 + B.Emax * t := add_le_add hZ2_le hint_le
        _ ≤ C_U := by
            dsimp [C_U]
            have ht1 : t ≤ 1 := htT.2.trans B.hT_le_one
            nlinarith [B.hEmax, ht1]

    have htravel :
        ‖TG.x i tstar - TG.x i (sPart r.castSucc)‖ ≤ C_ap * p ∨ Q < 1 := by
      by_cases hlt : Q < 1
      · exact Or.inr hlt
      left
      have heq : Q = 1 := le_antisymm hQle1 (le_of_not_gt hlt)
      have hlen := (hslength r).trans (min_le_right Q (p/Q))
      rw [heq,div_one] at hlen
      have hα : sPart r.castSucc ∈ TG.J := by rw [hJ_eq]; exact hsub ⟨le_rfl,hαβ⟩
      have ht : tstar ∈ TG.J := by rw [hJ_eq]; exact hsub hr_mem
      apply (info.flight _ hα _ ht hr_mem.1).trans
      rw [show C_ap*p=probeCap k_star*(p+p) by unfold C_ap;ring]
      exact mul_le_mul_of_nonneg_left (by linarith [hr_mem.2]) (probeCap_pos _).le
    have hstep := pull_step B (k := k) TG i
      (s := s) (α := sPart r.castSucc) (β := sPart r.succ) (tstar := tstar)
      (Q := Q) (p := p) (R := R) (C_ap := C_ap) (C_U := C_U)
      (Y := Yfun) (U := Ufun)
      hTt hsB hαβ hsub (by simpa [L] using hslength r)
      hQpos hQle1 hp hRQ' hg (by simpa [w] using hsint r) hU_cont hY_int hU_int
      hr_mem ⟨hQ2lt, hQle⟩ hr htravel hUbound hCap_nn hCU_nn
    refine mem_iUnion.mpr ⟨r, ?_⟩
    change probeR (TG.x i) Yfun (sPart r.castSucc) ≤ C_r * p ∧
      ‖(if Q < 1 then TG.v i (sPart r.castSucc) else 0) - Ufun (sPart r.castSucc)‖ ≤ C_rel * Q
    exact ⟨by simpa [C_r] using hstep.1, by simpa [C_rel] using hstep.2⟩
  -- finite union bound
  have hfin_union : S.P (⋃ r : Fin m, F r) ≠ ⊤ := by
    have h1 : S.P (⋃ r : Fin m, F r) ≤ S.P Set.univ := measure_mono (subset_univ _)
    have h2 : S.P Set.univ = 1 := S.hP.measure_univ
    rw [h2] at h1
    exact ne_top_of_le_ne_top (by norm_num) h1
  have hE_le : S.P.real E ≤ S.P.real (E ∩ A) := by
    have hsubE : E ⊆ (E ∩ A) ∪ Aᶜ := by
      intro ω hω
      by_cases hm : ω ∈ A
      · exact Or.inl ⟨hω, hm⟩
      · exact Or.inr hm
    have hfin : S.P ((E ∩ A) ∪ Aᶜ) ≠ ⊤ := by
      have h1 : S.P ((E ∩ A) ∪ Aᶜ) ≤ S.P Set.univ := measure_mono (subset_univ _)
      have h2 : S.P Set.univ = 1 := S.hP.measure_univ
      rw [h2] at h1
      exact ne_top_of_le_ne_top (by norm_num) h1
    have h1 : S.P.real E ≤ S.P.real ((E ∩ A) ∪ Aᶜ) := measureReal_mono hsubE hfin
    have h2 : S.P.real ((E ∩ A) ∪ Aᶜ) ≤ S.P.real (E ∩ A) + S.P.real Aᶜ :=
      measureReal_union_le _ _
    rw [hA_real_zero] at h2
    linarith
  have hunion : S.P.real (E ∩ A) ≤ S.P.real (⋃ r : Fin m, F r) :=
    measureReal_mono hE_sub hfin_union
  have hsum : S.P.real (⋃ r : Fin m, F r) ≤ ∑ r : Fin m, S.P.real (F r) :=
    measureReal_iUnion_fintype_le F
  -- probability of each left-endpoint event
  have hFr : ∀ r : Fin m, S.P.real (F r) ≤ Kden * p ^ 3 * Q ^ 3 := by
    intro r
    have hαT : sPart r.castSucc ∈ Icc (0 : ℝ) B.T :=
      ⟨h0a.trans (hs_mem r.castSucc).1,
        ((hs_mem r.castSucc).2.trans hbs).trans hsB⟩
    have hprob := pull_endpoint (B := B) (N := N) (Ω := Ω) (S := S)
      (j := j) (X := TG.x i) (X' := fun t => if Q < 1 then TG.v i t else 0) (t := sPart r.castSucc)
      (rpos := C_r * p) (rvel := C_rel * Q) hαT
      (mul_nonneg hCr_pos.le hp.le) (mul_nonneg hCrel_pos.le hQpos.le)
    have hset : {ω : Ω | probeR (TG.x i) (fun u => S.Y j u ω) (sPart r.castSucc) ≤
          C_r * p ∧ ‖(if Q < 1 then TG.v i (sPart r.castSucc) else 0) - S.U j (sPart r.castSucc) ω‖ ≤
          C_rel * Q} = F r := rfl
    rw [hset] at hprob
    calc S.P.real (F r) ≤
          B.Cf * ((4 * Real.pi / 3) ^ 2) * (C_r * p) ^ 3 * (C_rel * Q) ^ 3 := hprob
      _ = Kden * p ^ 3 * Q ^ 3 := by
          dsimp [Kden]
          ring
  have hsum_le : ∑ r : Fin m, S.P.real (F r) ≤
      ∑ _r : Fin m, Kden * p ^ 3 * Q ^ 3 :=
    Finset.sum_le_sum fun r _ => hFr r
  have hsum_const : ∑ _r : Fin m, Kden * p ^ 3 * Q ^ 3 =
      (m : ℝ) * (Kden * p ^ 3 * Q ^ 3) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmain : S.P.real E ≤ (m : ℝ) * (Kden * p ^ 3 * Q ^ 3) := by
    calc S.P.real E ≤ S.P.real (E ∩ A) := hE_le
      _ ≤ S.P.real (⋃ r : Fin m, F r) := hunion
      _ ≤ ∑ r : Fin m, S.P.real (F r) := hsum
      _ ≤ ∑ _r : Fin m, Kden * p ^ 3 * Q ^ 3 := hsum_le
      _ = (m : ℝ) * (Kden * p ^ 3 * Q ^ 3) := hsum_const
  have hmain2 : S.P.real E ≤
      ((3) * (1 + (W+2) * Q⁻¹ + h * Q / p)) * (Kden * p ^ 3 * Q ^ 3) := by
    refine hmain.trans ?_
    have hnonneg : 0 ≤ Kden * p ^ 3 * Q ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_right hcount2 hnonneg
  calc S.P.real E ≤ ((3) * (1 + (W+2) * Q⁻¹ + h * Q / p)) *
        (Kden * p ^ 3 * Q ^ 3) := hmain2
    _ = C * (1 + (probeH N / Real.sqrt R + 2) * Q⁻¹ + probeH N * Q / p) * Q ^ 3 * p ^ 3 := by
        dsimp [C, h, W]
        ring

end NewtonI
