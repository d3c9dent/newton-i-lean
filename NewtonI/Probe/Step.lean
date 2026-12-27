import NewtonI.Probe.Member
import CoulombR3.Section1.ProbeGrid
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeGrid.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

/-! ### Integral equations for the characteristic paths -/

variable {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `Y_j(b) - Y_j(a) = ∫_a^b U_j` for arbitrary `a,b ∈ [0,T]`. -/
lemma pull_characteristic_Y_sub (S : NewtonSample B N Ω) (j : Fin N) (ω : Ω)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) B.T) (hb : b ∈ Icc (0 : ℝ) B.T) :
    S.Y j b ω - S.Y j a ω = ∫ t in a..b, S.U j t ω := by
  have hYa : S.Y j a ω - (S.Z j ω).1 = ∫ t in (0 : ℝ)..a, S.U j t ω := S.Y_sub j ω ha
  have hYb : S.Y j b ω - (S.Z j ω).1 = ∫ t in (0 : ℝ)..b, S.U j t ω := S.Y_sub j ω hb
  have hU_cont : ContinuousOn (fun t => S.U j t ω) (Icc (0 : ℝ) B.T) := S.continuousOn_U j ω
  have hint_a : IntervalIntegrable (fun t => S.U j t ω) volume (0 : ℝ) a :=
    ContinuousOn.intervalIntegrable_of_Icc ha.1
      (hU_cont.mono (Icc_subset_Icc le_rfl ha.2))
  have hint_b : IntervalIntegrable (fun t => S.U j t ω) volume (0 : ℝ) b :=
    ContinuousOn.intervalIntegrable_of_Icc hb.1
      (hU_cont.mono (Icc_subset_Icc le_rfl hb.2))
  calc
    S.Y j b ω - S.Y j a ω =
        (S.Y j b ω - (S.Z j ω).1) - (S.Y j a ω - (S.Z j ω).1) := by abel
    _ = (∫ t in (0 : ℝ)..b, S.U j t ω) - (∫ t in (0 : ℝ)..a, S.U j t ω) := by rw [hYb, hYa]
    _ = ∫ t in a..b, S.U j t ω :=
      intervalIntegral.integral_interval_sub_left hint_b hint_a

/-- `t ↦ E(t, Y_j(t))` is continuous on `[0,T]`. -/
lemma pull_continuousOn_E_characteristic (S : NewtonSample B N Ω) (j : Fin N) (ω : Ω) :
    ContinuousOn (fun t => B.E t (S.Y j t ω)) (Icc (0 : ℝ) B.T) := by
  have hmap : ContinuousOn (fun t => (t, S.Y j t ω)) (Icc (0 : ℝ) B.T) :=
    continuousOn_id.prodMk (S.continuousOn_Y j ω)
  have hmaps : MapsTo (fun t => (t, S.Y j t ω)) (Icc (0 : ℝ) B.T)
      (Icc (0 : ℝ) B.T ×ˢ (Set.univ : Set R3)) := by
    intro t ht
    exact ⟨ht, Set.mem_univ _⟩
  simpa [Function.comp_def, Function.uncurry] using B.hE_cont.comp' hmap hmaps

/-- `U_j(b) - U_j(a) = ∫_a^b E(t, Y_j(t))` for arbitrary `a,b ∈ [0,T]`. -/
lemma pull_characteristic_U_sub (S : NewtonSample B N Ω) (j : Fin N) (ω : Ω)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) B.T) (hb : b ∈ Icc (0 : ℝ) B.T) :
    S.U j b ω - S.U j a ω = ∫ t in a..b, B.E t (S.Y j t ω) := by
  have hUa := S.U_sub j ω ha
  have hUb := S.U_sub j ω hb
  have hE_cont : ContinuousOn (fun t => B.E t (S.Y j t ω)) (Icc (0 : ℝ) B.T) :=
    pull_continuousOn_E_characteristic S j ω
  have hint_a : IntervalIntegrable (fun t => B.E t (S.Y j t ω)) volume (0 : ℝ) a :=
    ContinuousOn.intervalIntegrable_of_Icc ha.1
      (hE_cont.mono (Icc_subset_Icc le_rfl ha.2))
  have hint_b : IntervalIntegrable (fun t => B.E t (S.Y j t ω)) volume (0 : ℝ) b :=
    ContinuousOn.intervalIntegrable_of_Icc hb.1
      (hE_cont.mono (Icc_subset_Icc le_rfl hb.2))
  calc
    S.U j b ω - S.U j a ω =
        (S.U j b ω - (S.Z j ω).2) - (S.U j a ω - (S.Z j ω).2) := by abel
    _ = (∫ t in (0 : ℝ)..b, B.E t (S.Y j t ω)) -
          (∫ t in (0 : ℝ)..a, B.E t (S.Y j t ω)) := by rw [hUb, hUa]
    _ = ∫ t in a..b, B.E t (S.Y j t ω) :=
      intervalIntegral.integral_interval_sub_left hint_b hint_a

/-- The initial phase point of a fixed characteristic lies in the compact support with
probability one. -/
lemma pull_measure_support_compl_zero (S : NewtonSample B N Ω) (j : Fin N) :
    S.P {ω : Ω | ¬ (‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0)} = 0 := by
  let B0 : Set PhasePoint := {z | ‖z.1‖ + ‖z.2‖ ≤ B.C0}
  have hf_meas : Measurable (fun z : PhasePoint => ‖z.1‖ + ‖z.2‖) :=
    measurable_fst.norm.add measurable_snd.norm
  have hB0_meas : MeasurableSet B0 :=
    measurableSet_le hf_meas measurable_const
  have hpre : {ω : Ω | ¬ (‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0)} =
      (S.Z j) ⁻¹' B0ᶜ := rfl
  rw [hpre, ← Measure.map_apply (S.hZ_meas j) hB0_meas.compl, S.hZ_law j]
  have h0t : (0 : ℝ) ∈ Icc (0 : ℝ) B.T := ⟨le_rfl, B.hT.le⟩
  have hzero : ∀ z ∈ B0ᶜ, B.f 0 z = 0 := by
    intro z hz
    by_contra hne
    exact hz (B.hf_support 0 h0t z hne)
  rw [phaseDensity, withDensity_apply _ hB0_meas.compl]
  have hcongr : ∫⁻ z in B0ᶜ, ENNReal.ofReal (B.f 0 z) = ∫⁻ z in B0ᶜ, (0 : ENNReal) := by
    refine setLIntegral_congr_fun hB0_meas.compl ?_
    intro z hz
    simp [hzero z hz]
  rw [hcongr, lintegral_zero]

/-- The uppermost speed shell uses only displacement and the velocity
support of the characteristic. No uniform bound on the instantaneous
physical speed is used. -/
lemma pull_step
    (B : NewtonBackground) {k : ℕ} (TG : Net.TestGroup k) (i : Fin k)
    {s α β tstar Q p R C_ap C_U : ℝ} {Y U : ℝ → R3}
    (hts : TG.t₁ = s) (hsB : s ≤ B.T)
    (hαβ : α ≤ β) (hsub : Icc α β ⊆ Icc 0 s)
    (hlen : β - α ≤ min Q (p / Q))
    (hQpos : 0 < Q) (hQle1 : Q ≤ 1) (hp : 0 < p)
    (hRQ : R * (Real.log (TG.Z : ℝ)) ^ 2 ≤ Q)
    (hg : ∀ t ∈ Icc 0 s, ‖TG.g i t‖ ≤ R * (Real.log (TG.Z : ℝ)) ^ 2)
    (hvar : ∫ t in α..β, ‖TG.uDeriv i t‖ ≤ Q)
    (hU_cont : ContinuousOn U (Icc 0 s))
    (hY_int : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, Y b - Y a = ∫ t in a..b, U t)
    (hU_int : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, U b - U a = ∫ t in a..b, B.E t (Y t))
    (htstar : tstar ∈ Icc α β)
    (hshell : Q / 2 < probeB R (TG.v i) U tstar ∧ probeB R (TG.v i) U tstar ≤ Q)
    (hr : probeR (TG.x i) Y tstar ≤ p)

    (hx : ‖TG.x i tstar - TG.x i α‖ ≤ C_ap*p ∨ Q < 1)
    (hUbound : ∀ t ∈ Icc 0 s, ‖U t‖ ≤ C_U)
    (hCap_nn : 0 ≤ C_ap) (hCU_nn : 0 ≤ C_U) :
    probeR (TG.x i) Y α ≤ (C_ap + C_U + B.Emax + 5) * p ∧
      ‖(if Q < 1 then TG.v i α else 0) - U α‖ ≤ (C_ap + C_U + B.Emax + 4) * Q := by
  have h0α : 0 ≤ α := (hsub ⟨le_rfl, hαβ⟩).1
  have hβs : β ≤ s := (hsub ⟨hαβ, le_rfl⟩).2
  have h0s : 0 ≤ s := h0α.trans (hαβ.trans hβs)
  have hJ_eq : TG.J = Icc 0 s := by
    simp [Net.GroupSystem.J, TG.ht₀, hts]
  have hsubJ : Icc α β ⊆ TG.J := by rwa [hJ_eq]
  have hαJ : α ∈ TG.J := hsubJ ⟨le_rfl, hαβ⟩
  have hβJ : β ∈ TG.J := hsubJ ⟨hαβ, le_rfl⟩

  by_cases hlt : Q < 1
  swap
  · have hQ : Q = 1 := le_antisymm hQle1 (le_of_not_gt hlt)
    have hu := hUbound α (hsub ⟨le_rfl,hαβ⟩)
    rw [ite_eq_right hlt,hQ,mul_one,zero_sub,norm_neg]
    have hs : tstar - α ≤ p := by
      have he := hlen.trans (min_le_right _ _)
      rw [hQ,div_one] at he
      linarith [htstar.2]
    have hY : ‖Y tstar-Y α‖ ≤ C_U*p := by
      rw [hY_int α (hsub ⟨le_rfl,hαβ⟩) tstar (hsub htstar)]
      apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C_U) ?_) _
      · intro t ht
        rw [uIoc_of_le htstar.1] at ht
        exact hUbound _ (hsub ⟨ht.1.le,ht.2.trans htstar.2⟩)
      · rw [abs_of_nonneg (sub_nonneg.mpr htstar.1)]
        exact mul_le_mul_of_nonneg_left hs hCU_nn
    refine ⟨?_,by linarith [B.hEmax]⟩
    unfold probeR at hr ⊢
    have hv := hx.resolve_right hlt
    have htri := norm_sub_le_norm_sub_add_norm_sub (TG.x i α) (TG.x i tstar) (Y α)
    rw [norm_sub_rev (TG.x i α) (TG.x i tstar)] at htri
    linarith [norm_sub_le_norm_sub_add_norm_sub (TG.x i tstar) (Y tstar) (Y α),
      mul_nonneg B.hEmax hp.le]
  rw [ite_eq_left hlt]
  have hstarJ : tstar ∈ TG.J := hsubJ htstar
  -- integrability of `‖u_i'‖` on `[α,β]`
  have hw_int0 : IntervalIntegrable (fun t => TG.uDeriv i t) volume 0 s := by
    simpa [TG.ht₀, hts] using TG.uDeriv_intervalIntegrable i
  have hw_int_αβ : IntervalIntegrable (fun t => ‖TG.uDeriv i t‖) volume α β := by
    refine (hw_int0.norm).mono_set ?_
    rw [uIcc_of_le hαβ, uIcc_of_le h0s]
    exact Icc_subset_Icc h0α hβs
  -- integral of `u_i'` over any subinterval of `[α,β]` is at most `Q` in norm
  have hInt_le : ∀ a b : ℝ, a ∈ Icc α β → b ∈ Icc α β →
      ‖∫ t in a..b, TG.uDeriv i t‖ ≤ Q := by
    intro a b ha hb
    have h1 : ‖∫ t in a..b, TG.uDeriv i t‖ ≤ |∫ t in a..b, ‖TG.uDeriv i t‖| :=
      intervalIntegral.norm_integral_le_abs_integral_norm
    refine h1.trans ?_
    rcases le_total a b with hab | hba
    · have hnn : 0 ≤ ∫ t in a..b, ‖TG.uDeriv i t‖ :=
        intervalIntegral.integral_nonneg hab (fun t _ => norm_nonneg _)
      rw [abs_of_nonneg hnn]
      have hle : ∫ t in a..b, ‖TG.uDeriv i t‖ ≤
          ∫ t in α..β, ‖TG.uDeriv i t‖ :=
        intervalIntegral.integral_mono_interval ha.1 hab hb.2
          (Filter.Eventually.of_forall fun t => norm_nonneg _) hw_int_αβ
      exact hle.trans hvar
    · have hnn : 0 ≤ ∫ t in b..a, ‖TG.uDeriv i t‖ :=
        intervalIntegral.integral_nonneg hba (fun t _ => norm_nonneg _)
      have hle : ∫ t in b..a, ‖TG.uDeriv i t‖ ≤
          ∫ t in α..β, ‖TG.uDeriv i t‖ :=
        intervalIntegral.integral_mono_interval hb.1 hba ha.2
          (Filter.Eventually.of_forall fun t => norm_nonneg _) hw_int_αβ
      have habs : |∫ t in a..b, ‖TG.uDeriv i t‖| = ∫ t in b..a, ‖TG.uDeriv i t‖ := by
        rw [intervalIntegral.integral_symm b a, abs_neg, abs_of_nonneg hnn]
      rw [habs]
      exact hle.trans hvar
  have hnorm_u : ∀ t ∈ Icc α β, ‖TG.u i t - TG.u i tstar‖ ≤ Q := by
    intro t ht
    have heq : TG.u i t - TG.u i tstar = ∫ s in tstar..t, TG.uDeriv i s := by
      have h := TG.hu_int i tstar hstarJ t (hsubJ ht)
      simpa [Net.GroupSystem.uDeriv, Net.GroupSystem.partners] using h
    rw [heq]
    exact hInt_le tstar t htstar ht
  -- bound on the relative velocity at the hit time
  have hrel_star : ‖TG.v i tstar - U tstar‖ ≤ (C_ap + C_U + 1) * Q := by
    · have hmax_le : max (Real.sqrt R) ‖TG.v i tstar - U tstar‖ ≤ Q := by
        by_contra hgt
        push Not at hgt
        have hmin : Q < min 1 (max (Real.sqrt R) ‖TG.v i tstar - U tstar‖) :=
          lt_min hlt hgt
        have hb_le : probeB R (TG.v i) U tstar ≤ Q := hshell.2
        unfold probeB at hb_le
        linarith
      have hrel : ‖TG.v i tstar - U tstar‖ ≤ Q :=
        le_trans (le_max_right _ _) hmax_le
      have hK : (1 : ℝ) ≤ C_ap + C_U + 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hK hQpos.le
      linarith
  -- relative velocity stays `O(Q)` on the whole subinterval
  have hrel_t : ∀ t ∈ Icc α β,
      ‖TG.v i t - U t‖ ≤ (C_ap + C_U + B.Emax + 4) * Q := by
    intro t ht
    have htJ : t ∈ TG.J := hsubJ ht
    have ht_sub : t ∈ Icc 0 s := hsub ht
    have hstar_sub : tstar ∈ Icc 0 s := hsub htstar
    have hv_eq : TG.v i t - TG.v i tstar =
        (TG.u i t - TG.u i tstar) + (TG.g i t - TG.g i tstar) := by
      have h1 : TG.v i t = TG.u i t + TG.g i t := TG.hv_eq i t htJ
      have h2 : TG.v i tstar = TG.u i tstar + TG.g i tstar := TG.hv_eq i tstar hstarJ
      rw [h1, h2]
      abel
    have hv_bound : ‖TG.v i t - TG.v i tstar‖ ≤ 3 * Q := by
      calc ‖TG.v i t - TG.v i tstar‖
          = ‖(TG.u i t - TG.u i tstar) + (TG.g i t - TG.g i tstar)‖ := by rw [hv_eq]
        _ ≤ ‖TG.u i t - TG.u i tstar‖ + ‖TG.g i t - TG.g i tstar‖ := norm_add_le _ _
        _ ≤ Q + (‖TG.g i t‖ + ‖TG.g i tstar‖) := by
            gcongr
            · exact hnorm_u t ht
            · exact norm_sub_le _ _
        _ ≤ Q + (R * (Real.log (TG.Z : ℝ)) ^ 2 + R * (Real.log (TG.Z : ℝ)) ^ 2) := by
            gcongr
            · exact hg t ht_sub
            · exact hg tstar hstar_sub
        _ ≤ Q + (Q + Q) := by linarith [hRQ]
        _ = 3 * Q := by ring
    have hU_bound : ‖U t - U tstar‖ ≤ B.Emax * Q := by
      have heq : U t - U tstar = ∫ s in tstar..t, B.E s (Y s) :=
        hU_int tstar hstar_sub t ht_sub
      rw [heq]
      have hle : ‖∫ s in tstar..t, B.E s (Y s)‖ ≤ B.Emax * |t - tstar| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
        intro u hu
        have hu_ab : u ∈ Icc α β := by
          have h1 : u ∈ uIcc tstar t := Set.uIoc_subset_uIcc hu
          have h2 : u ∈ Icc (min tstar t) (max tstar t) := by simpa [Set.uIcc] using h1
          exact ⟨(le_min htstar.1 ht.1).trans h2.1,
            h2.2.trans (max_le htstar.2 ht.2)⟩
        have hu_sub : u ∈ Icc 0 s := hsub hu_ab
        have hu_T : u ∈ Icc 0 B.T := ⟨hu_sub.1, hu_sub.2.trans hsB⟩
        exact B.hE_bound u hu_T (Y u)
      have habs : |t - tstar| ≤ Q := by
        have h1 : |t - tstar| ≤ β - α := by
          rw [abs_sub_le_iff]
          constructor <;> linarith [ht.1, ht.2, htstar.1, htstar.2]
        have h2 : β - α ≤ Q := hlen.trans (min_le_left _ _)
        exact h1.trans h2
      calc ‖∫ s in tstar..t, B.E s (Y s)‖ ≤ B.Emax * |t - tstar| := hle
        _ ≤ B.Emax * Q := mul_le_mul_of_nonneg_left habs B.hEmax
    have htri : ‖TG.v i t - U t‖ ≤ 3 * Q + (C_ap + C_U + 1) * Q + B.Emax * Q := by
      have h1 : TG.v i t - U t =
          (TG.v i t - TG.v i tstar) + (TG.v i tstar - U tstar) + (U tstar - U t) := by
        abel
      rw [h1]
      calc ‖(TG.v i t - TG.v i tstar) + (TG.v i tstar - U tstar) + (U tstar - U t)‖
          ≤ ‖(TG.v i t - TG.v i tstar) + (TG.v i tstar - U tstar)‖ + ‖U tstar - U t‖ :=
            norm_add_le _ _
        _ ≤ ‖TG.v i t - TG.v i tstar‖ + ‖TG.v i tstar - U tstar‖ + ‖U tstar - U t‖ := by
            gcongr
            exact norm_add_le _ _
        _ ≤ 3 * Q + (C_ap + C_U + 1) * Q + B.Emax * Q := by
            have h3 : ‖U tstar - U t‖ ≤ B.Emax * Q := by
              rw [norm_sub_rev]
              exact hU_bound
            linarith
    calc ‖TG.v i t - U t‖ ≤ 3 * Q + (C_ap + C_U + 1) * Q + B.Emax * Q := htri
      _ = (C_ap + C_U + B.Emax + 4) * Q := by ring
  -- the distance bound at the left endpoint
  have h0_star : 0 ≤ tstar - α := sub_nonneg.mpr htstar.1
  have hdiff_int : (TG.x i tstar - Y tstar) - (TG.x i α - Y α) =
      ∫ s in α..tstar, (TG.v i s - U s) := by
    have hx := TG.hx_int i α hαJ tstar hstarJ
    have hy := hY_int α (hsub ⟨le_rfl, hαβ⟩) tstar (hsub htstar)
    have hv_int : IntervalIntegrable (fun s => TG.v i s) volume α tstar := by
      refine ContinuousOn.intervalIntegrable_of_Icc htstar.1 ?_
      exact (TG.hv_cont i).mono (fun s hs => hsubJ ⟨hs.1, hs.2.trans htstar.2⟩)
    have hU_int' : IntervalIntegrable (fun s => U s) volume α tstar := by
      refine ContinuousOn.intervalIntegrable_of_Icc htstar.1 ?_
      exact hU_cont.mono (fun s hs => hsub ⟨hs.1, hs.2.trans htstar.2⟩)
    calc (TG.x i tstar - Y tstar) - (TG.x i α - Y α)
        = (TG.x i tstar - TG.x i α) - (Y tstar - Y α) := by abel
      _ = (∫ s in α..tstar, TG.v i s) - (∫ s in α..tstar, U s) := by rw [hx, hy]
      _ = ∫ s in α..tstar, (TG.v i s - U s) := by
          rw [intervalIntegral.integral_sub hv_int hU_int']
  have hA_le : ‖∫ s in α..tstar, (TG.v i s - U s)‖ ≤
      (C_ap + C_U + B.Emax + 4) * p := by
    have hbound : ‖∫ s in α..tstar, (TG.v i s - U s)‖ ≤
        (C_ap + C_U + B.Emax + 4) * Q * |tstar - α| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro u hu
      have hu_ab : u ∈ Icc α β := by
        have h1 : u ∈ uIcc α tstar := Set.uIoc_subset_uIcc hu
        have h2 : u ∈ Icc α tstar := by simpa [uIcc_of_le htstar.1] using h1
        exact ⟨h2.1, h2.2.trans htstar.2⟩
      exact hrel_t u hu_ab
    have habs : |tstar - α| ≤ β - α := by
      rw [abs_of_nonneg h0_star]
      linarith [htstar.2]
    have hcoef_nn : 0 ≤ C_ap + C_U + B.Emax + 4 := by linarith [B.hEmax]
    have h1 : (C_ap + C_U + B.Emax + 4) * Q * |tstar - α| ≤
        (C_ap + C_U + B.Emax + 4) * Q * (β - α) := by
      gcongr
    have h2 : (C_ap + C_U + B.Emax + 4) * Q * (β - α) ≤
        (C_ap + C_U + B.Emax + 4) * Q * (p / Q) := by
      have hle : β - α ≤ p / Q := hlen.trans (min_le_right _ _)
      gcongr
    have h3 : (C_ap + C_U + B.Emax + 4) * Q * (p / Q) =
        (C_ap + C_U + B.Emax + 4) * p := by
      field_simp
    linarith
  refine ⟨?_, hrel_t α ⟨le_rfl, hαβ⟩⟩
  have htri_r : ‖TG.x i α - Y α‖ ≤
      ‖TG.x i tstar - Y tstar‖ + ‖(TG.x i tstar - Y tstar) - (TG.x i α - Y α)‖ := by
    have heq : TG.x i α - Y α =
        (TG.x i tstar - Y tstar) - ((TG.x i tstar - Y tstar) - (TG.x i α - Y α)) := by
      abel
    have hnorm : ‖TG.x i α - Y α‖ =
        ‖(TG.x i tstar - Y tstar) - ((TG.x i tstar - Y tstar) - (TG.x i α - Y α))‖ :=
      congrArg norm heq
    calc ‖TG.x i α - Y α‖ =
          ‖(TG.x i tstar - Y tstar) - ((TG.x i tstar - Y tstar) - (TG.x i α - Y α))‖ := hnorm
      _ ≤ ‖TG.x i tstar - Y tstar‖ +
            ‖(TG.x i tstar - Y tstar) - (TG.x i α - Y α)‖ := norm_sub_le _ _
  calc probeR (TG.x i) Y α = ‖TG.x i α - Y α‖ := rfl
    _ ≤ ‖TG.x i tstar - Y tstar‖ +
          ‖(TG.x i tstar - Y tstar) - (TG.x i α - Y α)‖ := htri_r
    _ ≤ p + (C_ap + C_U + B.Emax + 4) * p := by
        gcongr
        · simpa [probeR] using hr
        · rw [hdiff_int]
          exact hA_le
    _ = (C_ap + C_U + B.Emax + 5) * p := by ring


/-! ### Bounded-density probability of a left-endpoint event -/

/-- For a fixed time `t`, the probability that `Y_j(t)` lies within `rpos` of `X(t)` and
`U_j(t)` lies within `rvel` of `X'(t)` is at most
`Cf * (4π/3)^2 * rpos^3 * rvel^3`. -/
lemma pull_endpoint
    (B : NewtonBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (j : Fin N) (X X' : ℝ → R3) {t rpos rvel : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T) (hrpos : 0 ≤ rpos) (hrvel : 0 ≤ rvel) :
    S.P.real {ω : Ω | probeR X (fun u => S.Y j u ω) t ≤ rpos ∧
      ‖X' t - S.U j t ω‖ ≤ rvel} ≤
      B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 := by
  let Apos : Set R3 := Metric.closedBall (X t) rpos
  let Avel : Set R3 := Metric.closedBall (X' t) rvel
  let F : Set Ω := {ω | probeR X (fun u => S.Y j u ω) t ≤ rpos ∧
        ‖X' t - S.U j t ω‖ ≤ rvel}
  have hF_eq : F = (fun ω : Ω => (S.Y j t ω, S.U j t ω)) ⁻¹' (Apos ×ˢ Avel) := by
    ext ω
    simp [F, Apos, Avel, probeR, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hpair_meas : Measurable (fun ω : Ω => (S.Y j t ω, S.U j t ω)) :=
    (S.measurable_Y j t).prodMk (S.measurable_U j t)
  have hA_meas : MeasurableSet (Apos ×ˢ Avel) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have hP_F : S.P F = phaseDensity (B.f t) (Apos ×ˢ Avel) := by
    rw [hF_eq, ← Measure.map_apply hpair_meas hA_meas, S.law_at_time j ht]
  have hdens := NewtonSample.phaseDensity_apply_le B ht hA_meas
  have hvol_ne_top : volume (Apos ×ˢ Avel) ≠ ⊤ := by
    change volume (Metric.closedBall (X t) rpos ×ˢ
      Metric.closedBall (X' t) rvel) ≠ ⊤
    rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
      EuclideanSpace.volume_closedBall_fin_three,
      EuclideanSpace.volume_closedBall_fin_three]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hreal_dens : (phaseDensity (B.f t)).real (Apos ×ˢ Avel) ≤
      (ENNReal.ofReal B.Cf * volume (Apos ×ˢ Avel)).toReal := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne_top) hdens
  have hvol_real : (volume (Apos ×ˢ Avel)).toReal =
      (rpos ^ 3 * (Real.pi * 4 / 3)) * (rvel ^ 3 * (Real.pi * 4 / 3)) := by
    change (volume (Metric.closedBall (X t) rpos ×ˢ
      Metric.closedBall (X' t) rvel)).toReal = _
    rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
      EuclideanSpace.volume_closedBall_fin_three,
      EuclideanSpace.volume_closedBall_fin_three]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hrpos, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hrvel]
  calc S.P.real F = (phaseDensity (B.f t)).real (Apos ×ˢ Avel) := by
        rw [measureReal_def, measureReal_def, hP_F]
    _ ≤ (ENNReal.ofReal B.Cf * volume (Apos ×ˢ Avel)).toReal := hreal_dens
    _ = B.Cf * (volume (Apos ×ˢ Avel)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal B.hCf.le]
    _ = B.Cf * ((rpos ^ 3 * (Real.pi * 4 / 3)) * (rvel ^ 3 * (Real.pi * 4 / 3))) := by
        rw [hvol_real]
    _ = B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 := by ring

end NewtonI
