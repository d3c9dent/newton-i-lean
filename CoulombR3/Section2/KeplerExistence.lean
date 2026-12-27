import CoulombR3.Section2.PulseMain
import Mathlib.Analysis.ODE.ExistUnique

/-! Existence of repulsive Kepler trajectories from nonzero pin data. -/

open MeasureTheory Set Metric
open scoped Interval NNReal

namespace CoulombR3.Section2
open CoulombR3.Section1

private noncomputable def keplerCutoff (ρ : ℝ) (x : R3) : R3 :=
  ((max ρ ‖x‖) ^ 3)⁻¹ • x

private theorem keplerCutoff_eq {ρ : ℝ} {x : R3} (hx : ρ ≤ ‖x‖) :
    keplerCutoff ρ x = coulombK x := by
  simp only [keplerCutoff, coulombK, max_eq_right hx]

private theorem keplerCutoff_continuous {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (keplerCutoff ρ) :=
  (continuous_const.max continuous_norm |>.pow 3 |>.inv₀
    (fun x => (pow_pos (hρ.trans_le (le_max_left ρ ‖x‖)) 3).ne')).smul continuous_id

private theorem norm_keplerCutoff_le {ρ : ℝ} (hρ : 0 < ρ) (x : R3) :
    ‖keplerCutoff ρ x‖ ≤ (ρ ^ 2)⁻¹ := by
  let m := max ρ ‖x‖
  have hm : 0 < m := hρ.trans_le (le_max_left ..)
  rw [keplerCutoff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change (m ^ 3)⁻¹ * ‖x‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (le_max_right ρ ‖x‖) (by positivity)).trans ?_
  have he : (m ^ 3)⁻¹ * m = (m ^ 2)⁻¹ := by field_simp
  rw [he]
  exact inv_anti₀ (sq_pos_of_pos hρ) (pow_le_pow_left₀ hρ.le (le_max_left ..) 2)

private theorem keplerCutoff_lipschitzOn {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (keplerCutoff ρ) (closedBall (0 : R3) R) := by
  let B := max ρ R
  have hB : 0 < B := hρ.trans_le (le_max_left ..)
  let C := 3 * B ^ 2 / ρ ^ 6
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨⟨(ρ ^ 3)⁻¹ + C * R, by positivity⟩,
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
  have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hy
  let a := max ρ ‖x‖
  let b := max ρ ‖y‖
  have haρ : ρ ≤ a := le_max_left ..
  have hbρ : ρ ≤ b := le_max_left ..
  have ha := hρ.trans_le haρ
  have hb := hρ.trans_le hbρ
  have haB : a ≤ B := max_le_max le_rfl hxR
  have hbB : b ≤ B := max_le_max le_rfl hyR
  have hab : |a - b| ≤ ‖x - y‖ := by
    have h := (LipschitzWith.max (LipschitzWith.const ρ) (lipschitzWith_one_norm : LipschitzWith 1 (norm : R3 → ℝ))).dist_le_mul x y
    simpa only [a, b, dist_eq_norm, Real.norm_eq_abs, zero_le, max_eq_right,
      NNReal.coe_one, one_mul] using h
  have hs : 0 ≤ a ^ 2 + a * b + b ^ 2 := by positivity
  have hs' : a ^ 2 + a * b + b ^ 2 ≤ 3 * B ^ 2 := by
    nlinarith only [pow_le_pow_left₀ ha.le haB 2, pow_le_pow_left₀ hb.le hbB 2,
      mul_le_mul haB hbB hb.le hB.le]
  have hdiff : |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| ≤ C * ‖x - y‖ := by
    have he : (a ^ 3)⁻¹ - (b ^ 3)⁻¹ = (b - a) * (a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3) := by
      field_simp
      ring
    rw [he, abs_div, abs_mul, abs_of_nonneg hs, abs_of_pos (show 0 < a ^ 3 * b ^ 3 by positivity), abs_sub_comm b a]
    have hden : ρ ^ 6 ≤ a ^ 3 * b ^ 3 := by
      have h := mul_le_mul (pow_le_pow_left₀ hρ.le haρ 3) (pow_le_pow_left₀ hρ.le hbρ 3)
        (by positivity) (by positivity)
      simpa only [← pow_add] using h
    exact (div_le_div₀ (by positivity)
      (mul_le_mul hab hs' hs (norm_nonneg _)) (by positivity) hden).trans_eq (by dsimp [C]; ring)
  have hdiv : (a ^ 3)⁻¹ ≤ (ρ ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le haρ 3)
  have hsplit : keplerCutoff ρ x - keplerCutoff ρ y =
      (a ^ 3)⁻¹ • (x - y) + ((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • y := by
    simp only [keplerCutoff, ← show a = max ρ ‖x‖ from rfl, ← show b = max ρ ‖y‖ from rfl,
      smul_sub, sub_smul]
    abel
  rw [dist_eq_norm, dist_eq_norm, hsplit]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg (x - y))
  have h₂ := mul_le_mul hdiff hyR (norm_nonneg y) (by positivity)
  change _ ≤ ((ρ ^ 3)⁻¹ + C * R) * ‖x - y‖
  linarith only [h₁, h₂]

set_option maxHeartbeats 1300000 in
private theorem exists_cutoffKepler {N ρ T a : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (ha : a ∈ Icc 0 T) (x₀ v₀ : R3) :
    ∃ (x v : ℝ → R3), x a = x₀ ∧ v a = v₀ ∧
      ContinuousOn x (Icc 0 T) ∧ ContinuousOn v (Icc 0 T) ∧
      (∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, x t - x u = ∫ s in u..t, v s) ∧
      (∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, v t - v u =
        ∫ s in u..t, (2 / N) • keplerCutoff ρ (x s)) := by
  let D := 1 + 2 * T
  have hT : 0 ≤ T := ha.1.trans ha.2
  have hD : 0 < D := by dsimp [D]; positivity
  have hacc : 0 ≤ D * (2 / N) * (ρ ^ 2)⁻¹ := by positivity
  let vField (q : R3 × R3) : R3 × R3 :=
    (D⁻¹ • q.2, (D * (2 / N)) • keplerCutoff ρ q.1)
  let init : R3 × R3 := (x₀, D • v₀)
  let L : ℝ≥0 := ⟨2 * (1 + ‖v₀‖ + D * (2 / N) * (ρ ^ 2)⁻¹), by positivity⟩
  let R : ℝ≥0 := L * ⟨T, hT⟩
  have hR : (R : ℝ) = (L : ℝ) * T := rfl
  have hsize (q : R3 × R3) (hq : q ∈ closedBall init R) : ‖q - init‖ ≤ R := by
    rwa [mem_closedBall, dist_eq_norm] at hq
  have hpos (q : R3 × R3) (hq : q ∈ closedBall init R) : ‖q.1‖ ≤ ‖x₀‖ + R := by
    have h : ‖q.1 - x₀‖ ≤ R := (norm_fst_le (q - init)).trans (hsize q hq)
    have he : q.1 = (q.1 - x₀) + x₀ := (sub_add_cancel _ _).symm
    exact (congrArg norm he).le.trans ((norm_add_le ..).trans (by linarith only [h]))
  obtain ⟨K, hK⟩ := keplerCutoff_lipschitzOn hρ (show 0 ≤ ‖x₀‖ + (R : ℝ) by positivity)
  let K' : ℝ≥0 := ⟨D⁻¹ + D * (2 / N) * K, by positivity⟩
  have hlip : LipschitzOnWith K' vField (closedBall init R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, Prod.norm_def, dist_eq_norm]
    apply max_le
    · change ‖D⁻¹ • x.2 - D⁻¹ • y.2‖ ≤ (K' : ℝ) * ‖x - y‖
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (norm_snd_le (x - y)) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
    · have h := hK.dist_le_mul x.1 (by simpa only [mem_closedBall, dist_zero_right] using hpos x hx)
        y.1 (by simpa only [mem_closedBall, dist_zero_right] using hpos y hy)
      rw [dist_eq_norm, dist_eq_norm] at h
      have h' := h.trans (mul_le_mul_of_nonneg_left (norm_fst_le (x - y)) K.coe_nonneg)
      change ‖(D * (2 / N)) • keplerCutoff ρ x.1 - (D * (2 / N)) • keplerCutoff ρ y.1‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)
  have hL : ∀ q ∈ closedBall init R, ‖vField q‖ ≤ L := by
    intro q hq
    rw [Prod.norm_def]
    apply max_le
    · have h : ‖q.2 - D • v₀‖ ≤ R := (norm_snd_le (q - init)).trans (hsize q hq)
      have hv : ‖q.2‖ ≤ ‖D • v₀‖ + R := by
        have he : q.2 = D • v₀ + (q.2 - D • v₀) := (add_sub_cancel _ _).symm
        exact (congrArg norm he).le.trans ((norm_add_le ..).trans (by linarith only [h]))
      change ‖D⁻¹ • q.2‖ ≤ (L : ℝ)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hD, hR]
      have hhalf : T / D ≤ 1 / 2 := (div_le_iff₀ hD).2 (by dsimp [D]; linarith)
      have hcalc : D⁻¹ * (D * ‖v₀‖ + (L : ℝ) * T) = ‖v₀‖ + L * (T / D) := by field_simp
      rw [hcalc]
      have h := mul_le_mul_of_nonneg_left hhalf L.coe_nonneg
      have he : (L : ℝ) = 2 * (1 + ‖v₀‖ + D * (2 / N) * (ρ ^ 2)⁻¹) := rfl
      linarith only [he, h, hacc]
    · change ‖(D * (2 / N)) • keplerCutoff ρ q.1‖ ≤ (L : ℝ)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (norm_keplerCutoff_le hρ _) (by positivity)).trans ?_
      change _ ≤ 2 * (1 + ‖v₀‖ + D * (2 / N) * (ρ ^ 2)⁻¹)
      linarith only [hacc, norm_nonneg v₀]
  let pin : Icc (0 : ℝ) T := ⟨a, ha⟩
  have hPicard : IsPicardLindelof (fun _ => vField) pin init R 0 L K' := by
    refine ⟨fun _ _ => hlip, fun _ _ => continuousOn_const, fun _ _ => hL, ?_⟩
    change (L : ℝ) * max (T - a) (a - 0) ≤ (R : ℝ) - 0
    rw [sub_zero, sub_zero, hR]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith [ha.1]) ha.2) L.coe_nonneg
  obtain ⟨γ, hγa, hγ⟩ := hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change γ a = init at hγa
  have hcont : ContinuousOn γ (Icc 0 T) := fun t ht => (hγ t ht).continuousWithinAt
  let x (t : ℝ) := (γ t).1
  let v (t : ℝ) := D⁻¹ • (γ t).2
  have hx : ContinuousOn x (Icc 0 T) := continuous_fst.comp_continuousOn hcont
  have hv : ContinuousOn v (Icc 0 T) := (continuous_snd.comp_continuousOn hcont).const_smul D⁻¹
  have hvField : Continuous vField := by
    unfold vField
    exact (continuous_snd.const_smul D⁻¹).prodMk
      (((keplerCutoff_continuous hρ).comp continuous_fst).const_smul (D * (2 / N)))
  have hEq (u t : ℝ) (hu : u ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
      γ t - γ u = ∫ s in u..t, vField (γ s) := by
    have hi : ContinuousOn (fun s => vField (γ s)) (uIcc u t) :=
      (hvField.comp_continuousOn hcont).mono (uIcc_subset_Icc hu ht)
    have hInt : IntervalIntegrable (fun s => vField (γ s)) volume u t := hi.intervalIntegrable
    rcases le_total u t with h | h
    · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
        (hcont.mono (Icc_subset_Icc hu.1 ht.2)) (fun s hs => ?_) hInt).symm
      have hs' : s ∈ Ioo (0 : ℝ) T := ⟨hu.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
      exact (hγ s (Ioo_subset_Icc_self hs')).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
    · have h' := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
        (hcont.mono (Icc_subset_Icc ht.1 hu.2)) (fun s hs => by
          have hs' : s ∈ Ioo (0 : ℝ) T := ⟨ht.1.trans_lt hs.1, hs.2.trans_le hu.2⟩
          exact (hγ s (Ioo_subset_Icc_self hs')).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)) hInt.symm
      rw [intervalIntegral.integral_symm, h', neg_sub]
  refine ⟨x, v, ?_, ?_, hx, hv, ?_, ?_⟩
  · simpa only [x, init] using congrArg Prod.fst hγa
  · simp only [v, hγa, init, smul_smul, inv_mul_cancel₀ hD.ne', one_smul]
  · intro u hu t ht
    have he := congrArg (ContinuousLinearMap.fst ℝ R3 R3) (hEq u t hu ht)
    have hInt : IntervalIntegrable (fun s => vField (γ s)) volume u t :=
      ((hvField.comp_continuousOn hcont).mono (uIcc_subset_Icc hu ht)).intervalIntegrable
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hInt] at he
    exact he
  · intro u hu t ht
    let pr := D⁻¹ • ContinuousLinearMap.snd ℝ R3 R3
    have he := congrArg pr (hEq u t hu ht)
    have hInt : IntervalIntegrable (fun s => vField (γ s)) volume u t :=
      ((hvField.comp_continuousOn hcont).mono (uIcc_subset_Icc hu ht)).intervalIntegrable
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hInt, map_sub] at he
    change v t - v u = _ at he
    refine he.trans ?_
    apply intervalIntegral.integral_congr
    intro s _
    change D⁻¹ • ((D * (2 / N)) • keplerCutoff ρ (γ s).1) = _
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]

private noncomputable def keplerEnergy (N : ℝ) (x v : R3) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 + 2 / (N * ‖x‖)

set_option maxHeartbeats 1000000 in
private theorem cutoff_energy_const {N ρ T u t : ℝ} {x v : ℝ → R3}
    (hN : 0 < N) (hρ : 0 < ρ) (hu : u ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hx : ContinuousOn x (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hx_eq : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, x b - x a = ∫ s in a..b, v s)
    (hv_eq : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, v b - v a =
      ∫ s in a..b, (2 / N) • keplerCutoff ρ (x s))
    (hsafe : ∀ s ∈ uIcc u t, ρ ≤ ‖x s‖) :
    keplerEnergy N (x u) (v u) = keplerEnergy N (x t) (v t) := by
  let d := min u t
  let L := max u t - d
  have hL : 0 ≤ L := sub_nonneg.mpr (le_trans (min_le_left ..) (le_max_left ..))
  have hmap : MapsTo (fun s => s + d) (Icc 0 L) (uIcc u t) := by
    intro s hs
    change min u t ≤ s + d ∧ s + d ≤ max u t
    exact ⟨by linarith [hs.1], by linarith [hs.2, show L = max u t - min u t from rfl]⟩
  have hsub : uIcc u t ⊆ Icc 0 T := uIcc_subset_Icc hu ht
  have hmap' := (show MapsTo id (uIcc u t) (Icc 0 T) from hsub).comp hmap
  have hcont : Continuous (fun s : ℝ => s + d) := continuous_id.add continuous_const
  let K : KeplerSolution :=
    ⟨L, hL, N, hN, (fun s => x (s + d)), (fun s => v (s + d)),
      hx.comp hcont.continuousOn hmap', hv.comp hcont.continuousOn hmap',
      fun s hs => hρ.trans_le (hsafe _ (hmap hs)), ?_, ?_⟩
  · have hu' : u - d ∈ Icc 0 K.T := ⟨sub_nonneg.mpr (min_le_left ..),
      sub_le_sub_right (le_max_left ..) _⟩
    have ht' : t - d ∈ Icc 0 K.T := ⟨sub_nonneg.mpr (min_le_right ..),
      sub_le_sub_right (le_max_right ..) _⟩
    have he := K.energy_const hu' ht'
    simpa only [K, KeplerSolution.energy, keplerEnergy, sub_add_cancel] using he.symm
  · intro a ha b hb
    rw [intervalIntegral.integral_comp_add_right]
    exact hx_eq _ (hsub (hmap ha)) _ (hsub (hmap hb))
  · intro a ha b hb
    rw [intervalIntegral.integral_comp_add_right (fun t => (2 / N) • coulombK (x t)),
      hv_eq _ (hsub (hmap ha)) _ (hsub (hmap hb))]
    apply intervalIntegral.integral_congr
    intro s hs
    exact congrArg ((2 / N) • ·) (keplerCutoff_eq (hsafe _ (uIcc_subset_Icc (hmap ha) (hmap hb) hs)))

set_option maxHeartbeats 1200000 in
/-- The repulsive Kepler equation has a noncolliding solution throughout
every finite interval, matched at any pin with nonzero position. -/
theorem KeplerSolution.exists_from_pin {N T a : ℝ} (hN : 0 < N) (ha : a ∈ Icc 0 T)
    {x₀ : R3} (hx₀ : x₀ ≠ 0) (v₀ : R3) :
    ∃ K : KeplerSolution, K.T = T ∧ K.N = N ∧ K.z a = x₀ ∧ K.v a = v₀ := by
  let E₀ := keplerEnergy N x₀ v₀
  have hx₀' : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hE₀ : 0 < E₀ := by unfold E₀ keplerEnergy; positivity
  let ρ := min (‖x₀‖ / 2) (N * (E₀ + 1))⁻¹
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ₀ : ρ < ‖x₀‖ := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have hbarrier : E₀ < 2 / (N * ρ) := by
    have h : N * ρ ≤ (E₀ + 1)⁻¹ :=
      (mul_le_mul_of_nonneg_left (min_le_right ..) hN.le).trans_eq (by field_simp)
    have hE : 2 * (E₀ + 1) ≤ 2 / (N * ρ) := by
      have hh : E₀ + 1 ≤ (N * ρ)⁻¹ :=
        (inv_anti₀ (mul_pos hN hρ) h).trans_eq' (inv_inv _)
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  obtain ⟨x, v, hxa, hva, hx, hv, hx_eq, hv_eq⟩ := exists_cutoffKepler hN hρ ha x₀ v₀
  have haρ : ρ < ‖x a‖ := hxa ▸ hρ₀
  have hsafe : ∀ t ∈ Icc 0 T, ρ < ‖x t‖ := by
    by_contra! hb
    let Bad := {t ∈ Icc (0 : ℝ) T | ‖x t‖ ≤ ρ}
    obtain ⟨t, ht, htρ⟩ := hb
    have hB : Bad.Nonempty := ⟨t, ht, htρ⟩
    have hcB : IsCompact Bad := isCompact_Icc.of_isClosed_subset
      (hx.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (fun _ ht => ht.1)
    obtain ⟨c, hc, hmin⟩ := hcB.exists_isMinOn hB (continuous_id.sub continuous_const).abs.continuousOn
    have hc' : c ∈ Icc 0 T := hc.1
    have hcρ : ‖x c‖ ≤ ρ := hc.2
    have hdist (s : ℝ) (hs : s ∈ uIcc a c) (hsc : s ≠ c) : |s - a| < |c - a| := by
      rcases le_total a c with hac | hca
      · rw [uIcc_of_le hac] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hac)]
        exact sub_lt_sub_right (lt_of_le_of_ne hs.2 hsc) a
      · rw [uIcc_of_ge hca] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hca)]
        exact neg_lt_neg (sub_lt_sub_right (lt_of_le_of_ne hs.1 hsc.symm) a)
    have he : ‖x c‖ = ρ := by
      by_contra hne
      have hcρ' : ‖x c‖ < ρ := lt_of_le_of_ne hcρ hne
      have hval : ρ ∈ uIcc ‖x a‖ ‖x c‖ := by
        rw [uIcc_of_ge (hcρ.trans haρ.le)]
        exact ⟨hcρ, haρ.le⟩
      obtain ⟨s, hs, heq⟩ := intermediate_value_uIcc (hx.norm.mono (uIcc_subset_Icc ha hc')) hval
      have hsB : s ∈ Bad := ⟨uIcc_subset_Icc ha hc' hs, heq.le⟩
      have hsc : s ≠ c := by
        intro heq'
        exact hne (by simpa only [heq'] using heq)
      exact (not_le_of_gt (hdist s hs hsc)) (hmin hsB)
    have hsafe (s : ℝ) (hs : s ∈ uIcc a c) : ρ ≤ ‖x s‖ := by
      by_cases hsc : s = c
      · rw [hsc, he]
      · by_contra! hlt
        exact (not_le_of_gt (hdist s hs hsc)) (hmin
          (show s ∈ Bad from ⟨uIcc_subset_Icc ha hc' hs, hlt.le⟩))
    have hE := cutoff_energy_const hN hρ ha hc' hx hv hx_eq hv_eq hsafe
    rw [hxa, hva, show keplerEnergy N x₀ v₀ = E₀ from rfl] at hE
    unfold keplerEnergy at hE
    rw [he] at hE
    linarith only [hE, hbarrier, sq_nonneg ‖v c‖]
  let K : KeplerSolution :=
    ⟨T, ha.1.trans ha.2, N, hN, x, v, hx, hv, fun t ht => hρ.trans (hsafe t ht), hx_eq, ?_⟩
  · exact ⟨K, rfl, rfl, hxa, hva⟩
  · intro u hu t ht
    rw [hv_eq u hu t ht]
    exact intervalIntegral.integral_congr fun s hs =>
      congrArg ((2 / N) • ·) (keplerCutoff_eq (hsafe _ (uIcc_subset_Icc hu ht hs)).le)

end CoulombR3.Section2
