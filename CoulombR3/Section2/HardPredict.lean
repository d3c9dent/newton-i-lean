import CoulombR3.Section2.PulsePhysical
import CoulombR3.Section2.HardPredictCore

import CoulombR3.Section2.KeplerExistence
/-! Apply the core continuation bound using the actual pulse profile. -/

open Set MeasureTheory
open scoped Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

private theorem hardpredict_tail_integral_right
    {N c H a b : ℝ} (hN : 0 < N) (hc : 0 < c) (hH : 0 < H)
    (hab : a + H ≤ b) {r : ℝ → ℝ} (hr : ContinuousOn r (Icc (a + H) b))
    (hlo : ∀ t ∈ Icc (a + H) b, c * (t - a) ≤ r t) :
    (∫ t in (a + H)..b, (N * r t ^ 2)⁻¹) ≤ (N * c ^ 2 * H)⁻¹ := by
  have hd (t : ℝ) (ht : t ∈ Icc (a + H) b) : 0 < t - a := by linarith [ht.1]
  have h_inv : ContinuousOn (fun t => (t - a)⁻¹) (Icc (a + H) b) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun t ht => (hd t ht).ne'
  have hpos (t : ℝ) (ht : t ∈ Icc (a + H) b) : 0 < r t :=
    (mul_pos hc (hd t ht)).trans_le (hlo t ht)
  have hcont : ContinuousOn (fun t => (N * r t ^ 2)⁻¹) (Icc (a + H) b) :=
    (continuousOn_const.mul (hr.pow 2)).inv₀ fun t ht =>
      (mul_pos hN (pow_pos (hpos t ht) 2)).ne'
  have hmono : (∫ t in (a + H)..b, (N * r t ^ 2)⁻¹) ≤
      ∫ t in (a + H)..b, (N * c ^ 2)⁻¹ * (t - a)⁻¹ ^ 2 := by
    refine intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable_of_Icc hab)
      ((continuousOn_const.mul (h_inv.pow 2)).intervalIntegrable_of_Icc hab) fun t ht => ?_
    have h := inv_anti₀ (show 0 < N * (c * (t - a)) ^ 2 by positivity [hd t ht])
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [hd t ht]) (hlo t ht) 2) hN.le)
    exact h.trans_eq (by simp only [mul_pow, mul_inv, inv_pow, mul_assoc])
  have hi : (∫ t in (a + H)..b, (t - a)⁻¹ ^ 2) ≤ H⁻¹ := by
    have hderiv (t : ℝ) (ht : t ∈ Ioo (a + H) b) :
        HasDerivAt (fun x => -(x - a)⁻¹) ((t - a)⁻¹ ^ 2) t := by
      have ht' := (hd t (Ioo_subset_Icc_self ht)).ne'
      have hf := (((hasDerivAt_id t).sub_const a).inv ht').neg
      have hval : -(-1 / (id t - a) ^ 2) = (t - a)⁻¹ ^ 2 := by
        simp only [id_eq, neg_div, neg_neg, one_div, inv_pow]
      rw [hval] at hf
      exact hf
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab h_inv.neg hderiv
      ((h_inv.pow 2).intervalIntegrable_of_Icc hab)]
    change -(b - a)⁻¹ - -(a + H - a)⁻¹ ≤ H⁻¹
    rw [show a + H - a = H by ring]
    linarith only [inv_nonneg.mpr (hd b ⟨hab, le_rfl⟩).le]
  rw [intervalIntegral.integral_const_mul] at hmono
  exact (hmono.trans (mul_le_mul_of_nonneg_left hi (by positivity))).trans_eq (by simp only [mul_inv])

private theorem hardpredict_tail_integral_left
    {N c H a b : ℝ} (hN : 0 < N) (hc : 0 < c) (hH : 0 < H)
    (hba : b ≤ a - H) {r : ℝ → ℝ} (hr : ContinuousOn r (Icc b (a - H)))
    (hlo : ∀ t ∈ Icc b (a - H), c * (a - t) ≤ r t) :
    (∫ t in b..(a - H), (N * r t ^ 2)⁻¹) ≤ (N * c ^ 2 * H)⁻¹ := by
  have hmap : MapsTo (fun t : ℝ => 2 * a - t) (Icc (a + H) (2 * a - b)) (Icc b (a - H)) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hc' := hr.comp (continuous_const.sub continuous_id).continuousOn hmap
  have hlow (t : ℝ) (ht : t ∈ Icc (a + H) (2 * a - b)) :
      c * (t - a) ≤ r (2 * a - t) := by
    simpa only [show a - (2 * a - t) = t - a by ring] using hlo _ (hmap ht)
  have h := hardpredict_tail_integral_right hN hc hH (show a + H ≤ 2 * a - b by linarith)
    (r := fun t => r (2 * a - t)) hc' hlow
  rw [intervalIntegral.integral_comp_sub_left (fun t => (N * r t ^ 2)⁻¹) (2 * a),
    show 2 * a - (2 * a - b) = b by ring, show 2 * a - (a + H) = a - H by ring] at h
  exact h

namespace PulseProfile
variable {k : ℕ} {S : GroupSystem k} {i j : Fin k} (F : PulseProfile S i j)

theorem radial_profile_at_pin {a C₇ : ℝ} (ha : a ∈ Icc 0 S.t₁)
    (hpin : S.r i j a ≤ C₇ * F.p) :
    let B := 1 + C₇ / F.c
    ∀ t ∈ Icc 0 S.t₁,
      F.c / B * (F.p + F.Q * |t - a|) ≤ S.r i j t ∧
      S.r i j t ≤ F.C * B * (F.p + F.Q * |t - a|) := by
  dsimp only
  let B := 1 + C₇ / F.c
  have hp := F.p_pos
  have hQ := F.hQ
  have hc := F.hc
  have hC₇ : 0 ≤ C₇ :=
    nonneg_of_mul_nonneg_left ((F.hsep a ha).le.trans hpin) hp
  have hB : 0 < B := by dsimp [B]; positivity
  have hdist : F.Q * |a - F.tau| ≤ (C₇ / F.c) * F.p := by
    have h := ((F.hr a ha).1.trans hpin)
    have hl : F.c * (F.Q * |a - F.tau|) ≤ C₇ * F.p :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) hc.le).trans h
    have h' : F.Q * |a - F.tau| ≤ (C₇ * F.p) / F.c :=
      (le_div_iff₀ hc).2 (by linarith only [hl])
    exact h'.trans_eq (by ring)
  have hbound (d e : ℝ) (he : 0 ≤ e) (hle : d ≤ e + |a - F.tau|) :
      F.p + F.Q * d ≤ B * (F.p + F.Q * e) := by
    have hl := mul_le_mul_of_nonneg_left hle hQ.le
    have hC := div_nonneg hC₇ hc.le
    dsimp only [B]
    nlinarith only [hl, hdist, mul_nonneg hC (mul_nonneg hQ.le he)]
  intro t ht
  have hta : |t - a| ≤ |t - F.tau| + |a - F.tau| := by
    rw [abs_sub_comm a F.tau]
    exact abs_sub_le t F.tau a
  have htτ : |t - F.tau| ≤ |t - a| + |a - F.tau| := abs_sub_le t a F.tau
  have hlow := hbound _ _ (abs_nonneg _) hta
  have hhi := hbound _ _ (abs_nonneg _) htτ
  refine ⟨?_, (F.hr t ht).2.trans ?_⟩
  · calc
      _ ≤ (F.c / B) * (B * (F.p + F.Q * |t - F.tau|)) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = F.c * (F.p + F.Q * |t - F.tau|) := by field_simp
      _ ≤ _ := (F.hr t ht).1
  · exact (mul_le_mul_of_nonneg_left hhi F.hC.le).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
/-- The two-sided core comparison with its moment and perturbation bounds
computed directly from the pulse, the pin radius and the external field. -/
theorem hardpredict_core_of_pin
    (P : IsolatedPair) (Z : KeplerSolution)
    (hs : P.s = S.t₁) (hN : P.N = S.N) (hNZ : Z.N = P.N)
    (hrEq : ∀ t ∈ Icc 0 P.s, P.r t = S.r i j t)
    {l a b C₇ H G₀ : ℝ} (hla : l ≤ a) (hab : a ≤ b) (hl : 0 ≤ l) (hb : b ≤ P.s)
    (hbZ : b ≤ Z.T) (hlen : b - l ≤ 1)
    (hH : 0 ≤ H) (hleft : a - l ≤ H) (hright : b - a ≤ H)
    (hG₀ : 0 ≤ G₀) (hg : ∀ t ∈ Icc 0 P.s, ‖P.g t‖ ≤ G₀)
    (hpin : S.r i j a ≤ C₇ * F.p) (hya : P.y a = Z.z a) (hva : P.v a = Z.v a) :
    let B := 1 + C₇ / F.c
    let c := F.c / B
    let C := F.C * B
    let M := 24 * (c ^ 3)⁻¹ * pulseTheta S.N F.p F.Q
    let E := 2 * G₀ + P.D₀ * C * (F.p + F.Q * H) * H
    (1 + M * Real.exp M) * E < c * F.Q / 2 →
    (∀ t ∈ Icc l b, ‖P.y t - Z.z t‖ < P.r t / 2) ∧
    (∀ t ∈ Icc l b, ‖P.v t - Z.v t‖ ≤ (1 + M * Real.exp M) * E) ∧
    (∫ t in l..b, ‖(2 / P.N) • (coulombK (P.y t) - coulombK (Z.z t))‖ ≤
      2 * (M * Real.exp M * E)) := by
  dsimp only
  let B := 1 + C₇ / F.c
  let c := F.c / B
  let C := F.C * B
  let M := 24 * (c ^ 3)⁻¹ * pulseTheta S.N F.p F.Q
  let E := 2 * G₀ + P.D₀ * C * (F.p + F.Q * H) * H
  intro hsmall
  have hsub : Icc l b ⊆ Icc 0 P.s := Icc_subset_Icc hl hb
  have ha := hsub (show a ∈ Icc l b from ⟨hla, hab⟩)
  have ha' : a ∈ Icc 0 S.t₁ := hs ▸ ha
  have hc₀ := F.hc
  have hC₀ := F.hC
  have hp := F.p_pos
  have hQ := F.hQ
  have hN' := P.hN
  have hD := P.hD₀
  have hC₇ : 0 ≤ C₇ :=
    nonneg_of_mul_nonneg_left ((F.hsep a ha').le.trans hpin) hp
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hM : 0 ≤ M := by unfold M pulseTheta; positivity [S.hN]
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hrad (t : ℝ) (ht : t ∈ Icc 0 P.s) :
      c * (F.p + F.Q * |t - a|) ≤ P.r t ∧ P.r t ≤ C * (F.p + F.Q * |t - a|) := by
    rw [hrEq t ht]
    exact F.radial_profile_at_pin ha' hpin t (hs ▸ ht)
  have hbound : (∫ t in (0 : ℝ)..P.s, |t - a| / (P.N * P.r t ^ 3)) ≤
      (1 / c ^ 3) * pulseTheta P.N F.p F.Q :=
    (IsolatedPair.lemma_2_3_pulse_integrals P.hN hp hQ hc P.hs ha P.r_cont
      (fun t ht => (hrad t ht).1)).2
  have hfull (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ P.s) :
      (∫ t in u..v, |t - a| * (24 / (P.N * P.r t ^ 3))) ≤ M := by
    have hcont : ContinuousOn (fun t => |t - a| / (P.N * P.r t ^ 3)) (Icc 0 P.s) :=
      (continuous_id.sub continuous_const).abs.continuousOn.div
        (continuousOn_const.mul (P.r_cont.pow 3)) (fun t ht =>
          (mul_pos P.hN (pow_pos (P.r_pos ht) 3)).ne')
    have hInt : IntervalIntegrable (fun t => |t - a| / (P.N * P.r t ^ 3)) volume 0 P.s :=
      hcont.intervalIntegrable_of_Icc P.hs
    have h := intervalIntegral.integral_mono_interval hu huv hv
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        positivity [P.hN, P.r_pos (show t ∈ Icc 0 P.s from ⟨ht.1.le, ht.2⟩)])
      hInt
    have heq (t : ℝ) : |t - a| * (24 / (P.N * P.r t ^ 3)) =
        24 * (|t - a| / (P.N * P.r t ^ 3)) := by ring
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h.trans hbound) (by norm_num)).trans_eq
      (by rw [hN]; unfold M; ring)
  have hpert (t : ℝ) (ht : t ∈ Icc l b) : ‖P.g t - P.g a + ∫ u in a..t, P.E u‖ ≤ E := by
    have hd (u : ℝ) (hu : u ∈ Icc l b) : |u - a| ≤ H :=
      abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hi : ‖∫ u in a..t, P.E u‖ ≤ P.D₀ * C * (F.p + F.Q * H) * H := by
      have hp' : 0 ≤ P.D₀ * C * (F.p + F.Q * H) := by positivity
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := P.D₀ * C * (F.p + F.Q * H))
        (fun u hu => ?_)).trans (mul_le_mul_of_nonneg_left (hd t ht) hp')
      have hu' := uIcc_subset_Icc (show a ∈ Icc l b from ⟨hla, hab⟩) ht (uIoc_subset_uIcc hu)
      exact (P.hE_le u (hsub hu')).trans ((mul_le_mul_of_nonneg_left
        ((hrad u (hsub hu')).2.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd u hu') hQ.le)) hC.le)) hD).trans_eq (by ring))
    dsimp only [E]
    exact (norm_add_le ..).trans (add_le_add
      ((norm_sub_le ..).trans (by linarith only [hg t (hsub ht), hg a ha])) hi)
  refine P.hardpredict_physical_core Z hNZ hla hab hl hb hbZ hlen hya hva
    (mul_pos hc hQ) hM hE (fun t ht => ?_) hsmall hpert
    (hfull l a hl hla ha.2) (hfull a b ha.1 hab hb)
  have h : c * (F.Q * |t - a|) ≤ c * (F.p + F.Q * |t - a|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) hc.le
  rw [mul_assoc]
  exact h.trans (hrad t (hsub ht)).1

set_option maxHeartbeats 1800000 in
/-- Combine the core comparison with both force tails, clipping the
core at the actual prefix endpoints. -/
theorem hardpredict_force_on_prefix
    (P : IsolatedPair) (Z : KeplerSolution)
    (hs : P.s = S.t₁) (hN : P.N = S.N) (hNZ : Z.N = P.N)
    (hrEq : ∀ t ∈ Icc 0 P.s, P.r t = S.r i j t)
    (hsZ : P.s ≤ Z.T) (hs₁ : P.s ≤ 1)
    {a C₇ H G₀ c₁ C₁ : ℝ} (ha : a ∈ Icc 0 P.s) (hH : 0 < H)
    (hG₀ : 0 ≤ G₀) (hg : ∀ t ∈ Icc 0 P.s, ‖P.g t‖ ≤ G₀)
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hcC : c₁ ≤ 4 * C₁ ^ 2)
    (hEn : c₁ * F.Q ^ 2 ≤ Z.energy a)
    (hv : ∀ t ∈ Icc 0 Z.T, ‖Z.v t‖ ≤ C₁ * F.Q)
    (hpin : S.r i j a ≤ C₇ * F.p) (hsmallPin : C₇ * F.p ≤ (c₁ / (4 * C₁)) * H * F.Q)
    (hya : P.y a = Z.z a) (hva : P.v a = Z.v a) :
    let B := 1 + C₇ / F.c
    let c := F.c / B
    let C := F.C * B
    let M := 24 * (c ^ 3)⁻¹ * pulseTheta S.N F.p F.Q
    let E := 2 * G₀ + P.D₀ * C * (F.p + F.Q * H) * H
    (1 + M * Real.exp M) * E < c * F.Q / 2 →
    (∫ t in (0 : ℝ)..P.s, P.N⁻¹ * ‖coulombK (P.y t) - coulombK (Z.z t)‖) ≤
      M * Real.exp M * E + 2 * ((c ^ 2)⁻¹ + (2 * C₁ / c₁) ^ 2) / (P.N * F.Q ^ 2 * H) := by
  dsimp only
  let B := 1 + C₇ / F.c
  let c := F.c / B
  let C := F.C * B
  let M := 24 * (c ^ 3)⁻¹ * pulseTheta S.N F.p F.Q
  let E := 2 * G₀ + P.D₀ * C * (F.p + F.Q * H) * H
  let l := max 0 (a - H)
  let b := min P.s (a + H)
  intro hsmall
  have hN' := P.hN
  have hQ := F.hQ
  have hp := F.p_pos
  have hc' := F.hc
  have ha' : a ∈ Icc 0 S.t₁ := hs ▸ ha
  have haZ : a ∈ Icc 0 Z.T := ⟨ha.1, ha.2.trans hsZ⟩
  have hC₇ : 0 ≤ C₇ :=
    nonneg_of_mul_nonneg_left ((F.hsep a ha').le.trans hpin) hp
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have h0l : 0 ≤ l := le_max_left ..
  have hla : l ≤ a := max_le ha.1 (by linarith)
  have hab : a ≤ b := le_min ha.2 (by linarith)
  have hbs : b ≤ P.s := min_le_left ..
  have hlH : a - l ≤ H := by linarith only [show a - H ≤ l from le_max_right ..]
  have hbH : b - a ≤ H := by linarith only [show b ≤ a + H from min_le_right ..]
  have hlen : b - l ≤ 1 := by linarith only [hbs, h0l, hs₁]
  let f (t : ℝ) := P.N⁻¹ * ‖coulombK (P.y t) - coulombK (Z.z t)‖
  have hf : ContinuousOn f (Icc 0 P.s) :=
    continuousOn_const.mul (P.coulombK_y_cont.sub
      (Z.coulombK_z_cont.mono (Icc_subset_Icc le_rfl hsZ))).norm
  have hradius (t : ℝ) (ht : t ∈ Icc 0 P.s) : c * F.Q * |t - a| ≤ P.r t := by
    rw [hrEq t ht, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) hc.le).trans
      ((F.radial_profile_at_pin ha' hpin t (hs ▸ ht)).1)
  have hzpin : ‖Z.z a‖ ≤ C₇ * F.p := by
    rw [← hya, ← IsolatedPair.r, hrEq a ha]
    exact hpin
  have hc_bound : 0 ≤ ((c ^ 2)⁻¹ + (2 * C₁ / c₁) ^ 2) / (P.N * F.Q ^ 2 * H) := by positivity
  have hleft : (∫ t in (0 : ℝ)..l, f t) ≤ ((c ^ 2)⁻¹ + (2 * C₁ / c₁) ^ 2) / (P.N * F.Q ^ 2 * H) := by
    by_cases haH : H ≤ a
    · have hl' : l = a - H := max_eq_right (sub_nonneg.mpr haH)
      rw [hl']
      have hsub : Icc 0 (a - H) ⊆ Icc 0 P.s := Icc_subset_Icc le_rfl (by linarith [ha.2])
      have hybound := hardpredict_tail_integral_left hN' (mul_pos hc hQ) hH
        (sub_nonneg.mpr haH) (P.r_cont.mono hsub)
        (fun t ht => by
          have hta : t ≤ a := by linarith [ht.2]
          simpa only [abs_of_nonpos (sub_nonpos.mpr hta), neg_sub] using hradius t (hsub ht))
      have hzbound := (Z.lemma_2_3_hardpredict_side_left haZ hH hQ hp hc₁ hC₁ hC₇ hcC
        hEn hv hzpin hsmallPin haH).2
      have hZsub : Icc 0 (a - H) ⊆ Icc 0 Z.T := hsub.trans (Icc_subset_Icc le_rfl hsZ)
      have hcy : ContinuousOn (fun t => (P.N * P.r t ^ 2)⁻¹) (Icc 0 (a - H)) :=
        (continuousOn_const.mul ((P.r_cont.mono hsub).pow 2)).inv₀
          (fun t ht => (mul_pos P.hN (pow_pos (P.r_pos (hsub ht)) 2)).ne')
      have hcz : ContinuousOn (fun t => (Z.N * ‖Z.z t‖ ^ 2)⁻¹) (Icc 0 (a - H)) :=
        (continuousOn_const.mul ((Z.hz_cont.mono hZsub).norm.pow 2)).inv₀
          (fun t ht => (mul_pos Z.hN (pow_pos (Z.hz_pos t (hZsub ht)) 2)).ne')
      have hmono : (∫ t in (0 : ℝ)..(a - H), f t) ≤
          ∫ t in (0 : ℝ)..(a - H), (P.N * P.r t ^ 2)⁻¹ + (Z.N * ‖Z.z t‖ ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on (sub_nonneg.mpr haH)
        ((hf.mono hsub).intervalIntegrable_of_Icc (sub_nonneg.mpr haH))
        ((hcy.add hcz).intervalIntegrable_of_Icc (sub_nonneg.mpr haH))
        (fun t _ => by
          simpa only [f, hNZ, IsolatedPair.r, mul_inv, ← mul_add, norm_coulombK] using
            mul_le_mul_of_nonneg_left (norm_sub_le (coulombK (P.y t)) (coulombK (Z.z t))) (inv_nonneg.mpr hN'.le))
      rw [intervalIntegral.integral_add (hcy.intervalIntegrable_of_Icc (sub_nonneg.mpr haH))
        (hcz.intervalIntegrable_of_Icc (sub_nonneg.mpr haH))] at hmono
      rw [hNZ] at hzbound hmono
      exact (hmono.trans (add_le_add hybound hzbound)).trans_eq (by field_simp)
    · rw [show l = 0 from max_eq_left (by linarith), intervalIntegral.integral_same]
      exact hc_bound
  have hright : (∫ t in b..P.s, f t) ≤ ((c ^ 2)⁻¹ + (2 * C₁ / c₁) ^ 2) / (P.N * F.Q ^ 2 * H) := by
    by_cases haH : a + H ≤ P.s
    · have hb' : b = a + H := min_eq_right haH
      rw [hb']
      have htime : 0 ≤ a + H := by linarith [ha.1]
      have hsub : Icc (a + H) P.s ⊆ Icc 0 P.s := Icc_subset_Icc htime le_rfl
      have hybound := hardpredict_tail_integral_right hN' (mul_pos hc hQ) hH haH
        (P.r_cont.mono hsub)
        (fun t ht => by
          have hta : a ≤ t := by linarith [ht.1]
          simpa only [abs_of_nonneg (sub_nonneg.mpr hta)] using hradius t (hsub ht))
      have hzbound := (Z.lemma_2_3_hardpredict_side_right haZ hH hQ hp hc₁ hC₁ hC₇ hcC
        hEn hv hzpin hsmallPin (haH.trans hsZ)).2
      have hZsub : Icc (a + H) P.s ⊆ Icc 0 Z.T := Icc_subset_Icc htime hsZ
      have hcy : ContinuousOn (fun t => (P.N * P.r t ^ 2)⁻¹) (Icc (a + H) P.s) :=
        (continuousOn_const.mul ((P.r_cont.mono hsub).pow 2)).inv₀
          (fun t ht => (mul_pos P.hN (pow_pos (P.r_pos (hsub ht)) 2)).ne')
      have hcz : ContinuousOn (fun t => (Z.N * ‖Z.z t‖ ^ 2)⁻¹) (Icc (a + H) Z.T) :=
        (continuousOn_const.mul ((Z.hz_cont.mono (Icc_subset_Icc htime le_rfl)).norm.pow 2)).inv₀
          (fun t ht => (mul_pos Z.hN (pow_pos (Z.hz_pos t ⟨htime.trans ht.1, ht.2⟩) 2)).ne')
      have hIntZ : IntervalIntegrable (fun t => (Z.N * ‖Z.z t‖ ^ 2)⁻¹) volume (a + H) Z.T :=
        hcz.intervalIntegrable_of_Icc (haH.trans hsZ)
      have hz' := (intervalIntegral.integral_mono_interval le_rfl haH hsZ
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by positivity [Z.hN])
        hIntZ).trans hzbound
      have hcz' := hcz.mono (Icc_subset_Icc le_rfl hsZ)
      have hmono : (∫ t in (a + H)..P.s, f t) ≤
          ∫ t in (a + H)..P.s, (P.N * P.r t ^ 2)⁻¹ + (Z.N * ‖Z.z t‖ ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on haH ((hf.mono hsub).intervalIntegrable_of_Icc haH)
        ((hcy.add hcz').intervalIntegrable_of_Icc haH)
        (fun t _ => by
          simpa only [f, hNZ, IsolatedPair.r, mul_inv, ← mul_add, norm_coulombK] using
            mul_le_mul_of_nonneg_left (norm_sub_le (coulombK (P.y t)) (coulombK (Z.z t))) (inv_nonneg.mpr hN'.le))
      rw [intervalIntegral.integral_add (hcy.intervalIntegrable_of_Icc haH)
        (hcz'.intervalIntegrable_of_Icc haH)] at hmono
      rw [hNZ] at hz' hmono
      exact (hmono.trans (add_le_add hybound hz')).trans_eq (by field_simp)
    · rw [show b = P.s from min_eq_left (le_of_not_ge haH), intervalIntegral.integral_same]
      exact hc_bound
  have hcore := (F.hardpredict_core_of_pin P Z hs hN hNZ hrEq hla hab h0l hbs
    (hbs.trans hsZ) hlen hH.le hlH hbH hG₀ hg hpin hya hva hsmall).2.2
  have hceq (t : ℝ) : ‖(2 / P.N) • (coulombK (P.y t) - coulombK (Z.z t))‖ = 2 * f t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
    unfold f
    ring
  simp_rw [hceq, intervalIntegral.integral_const_mul] at hcore
  change 2 * (∫ t in l..b, f t) ≤ 2 * (M * Real.exp M * E) at hcore
  have h0b := h0l.trans (hla.trans hab)
  have hfb : IntervalIntegrable f volume b P.s :=
    (hf.mono (Icc_subset_Icc h0b le_rfl)).intervalIntegrable_of_Icc hbs
  have hfl : IntervalIntegrable f volume 0 l :=
    (hf.mono (Icc_subset_Icc le_rfl (hla.trans ha.2))).intervalIntegrable_of_Icc h0l
  have hfc : IntervalIntegrable f volume l b :=
    (hf.mono (Icc_subset_Icc h0l hbs)).intervalIntegrable_of_Icc (hla.trans hab)
  change (∫ t in (0 : ℝ)..P.s, f t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfl.trans hfc) hfb,
    ← intervalIntegral.integral_add_adjacent_intervals hfl hfc]
  change _ ≤ M * Real.exp M * E +
    2 * ((c ^ 2)⁻¹ + (2 * C₁ / c₁) ^ 2) / (P.N * F.Q ^ 2 * H)
  rw [mul_div_assoc]
  linarith only [hleft, hright, hcore]

/-- The negative pin is the constant-velocity extension; transporting it
to zero recovers the physical initial relative position. -/
theorem negative_pin_position (P : IsolatedPair) {t : ℝ} (ht : t ≤ 0) :
    (P.y 0 + t • P.v 0) + (max t 0 - t) • P.v 0 = P.y (max t 0) := by
  rw [max_eq_right ht, zero_sub, neg_smul]
  abel

set_option maxHeartbeats 1200000 in
/-- A close pin gives a global Kepler comparison on the full time interval
and uniform energy, speed and impulse bounds in units of the pulse speed. -/
theorem exists_kepler_at_pin (P : IsolatedPair) {T a R₀ : ℝ}
    (hsT : P.s ≤ T) (ha : a ∈ Icc 0 P.s) (hs : P.s = S.t₁) (hN : P.N = S.N)
    (hrEq : P.r a = S.r i j a) (hvEq : P.v a = S.vRel i j a)
    (hR₀ : 1 ≤ R₀) (hraw : P.rawPhaseScale a ≤ R₀)
    (hpin : P.r a ≤ F.Q / (2 * F.Cq)) :
    let c₁ := (16 * F.Cq ^ 2)⁻¹
    let C₁ := 1 + 6 * (R₀ * F.Cq) ^ 2
    ∃ Z : KeplerSolution, Z.T = T ∧ Z.N = P.N ∧ Z.z a = P.y a ∧ Z.v a = P.v a ∧
      c₁ * F.Q ^ 2 ≤ Z.energy a ∧
      (∀ t ∈ Icc 0 T, ‖Z.v t‖ ≤ C₁ * F.Q) ∧
      (∫ u in (0 : ℝ)..T, (Z.N * ‖Z.z u‖ ^ 2)⁻¹) ≤ C₁ * F.Q := by
  dsimp only
  let c₁ := (16 * F.Cq ^ 2)⁻¹
  let C₁ := 1 + 6 * (R₀ * F.Cq) ^ 2
  have hr := P.r_pos ha
  have hya : P.y a ≠ 0 := norm_pos_iff.mp hr
  have haT : a ∈ Icc 0 T := ⟨ha.1, ha.2.trans hsT⟩
  obtain ⟨Z, hZT, hZN, hz, hv⟩ := KeplerSolution.exists_from_pin P.hN haT hya (P.v a)
  have hQ := F.hQ
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hN' := P.hN
  have hR : 0 < R₀ := zero_lt_one.trans_le hR₀
  have ha' : a ∈ Icc 0 S.t₁ := hs ▸ ha
  let j₀ := (Real.sqrt (P.N * P.r a))⁻¹
  have hj : 0 ≤ j₀ := by dsimp [j₀]; positivity
  have hj₂ : j₀ ^ 2 = (P.N * P.r a)⁻¹ := by
    dsimp [j₀]
    rw [inv_pow, Real.sq_sqrt (mul_nonneg P.hN.le hr.le)]
  have hq : P.phaseScale a = S.qScale i j a := by
    simp only [IsolatedPair.phaseScale, IsolatedPair.rawPhaseScale, GroupSystem.qScale, hrEq, hvEq, hN]
  have hqlo : F.Q / F.Cq ≤ P.rawPhaseScale a :=
    ((F.hq a ha').1.trans_eq hq.symm).trans (min_le_right ..)
  have hqhi : P.rawPhaseScale a ≤ (R₀ * F.Cq) * F.Q := by
    have h : P.rawPhaseScale a ≤ R₀ * P.phaseScale a := by
      by_cases hcase : P.rawPhaseScale a ≤ 1
      · rw [IsolatedPair.phaseScale, min_eq_right hcase]
        exact le_mul_of_one_le_left (hr.le.trans (by
          change P.r a ≤ P.r a + ‖P.v a‖ + j₀
          linarith only [hj, norm_nonneg (P.v a)])) hR₀
      · rw [IsolatedPair.phaseScale, min_eq_left (le_of_not_ge hcase), mul_one]
        exact hraw
    rw [hq] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (F.hq a ha').2 hR.le)).trans_eq (by ring)
  have he : Z.energy a = (1 / 2 : ℝ) * ‖P.v a‖ ^ 2 + 2 * j₀ ^ 2 := by
    rw [KeplerSolution.energy, hv, hz, hZN, hj₂, div_eq_mul_inv 2]
    rfl
  have heLow : c₁ * F.Q ^ 2 ≤ Z.energy a := by
    have hL : F.Q / (2 * F.Cq) ≤ ‖P.v a‖ + j₀ := by
      change F.Q / F.Cq ≤ P.r a + ‖P.v a‖ + j₀ at hqlo
      have h : F.Q / F.Cq = 2 * (F.Q / (2 * F.Cq)) := by ring
      linarith only [hqlo, hpin, h]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ F.Q / (2 * F.Cq)) hL 2
    have heq : c₁ * F.Q ^ 2 = (1 / 4 : ℝ) * (F.Q / (2 * F.Cq)) ^ 2 := by
      unfold c₁
      ring
    rw [he, heq]
    nlinarith only [hsq, sq_nonneg (‖P.v a‖ - j₀), sq_nonneg j₀]
  have heHi : Z.energy a ≤ 3 * (R₀ * F.Cq) ^ 2 * F.Q ^ 2 := by
    change P.r a + ‖P.v a‖ + j₀ ≤ (R₀ * F.Cq) * F.Q at hqhi
    have hv' : ‖P.v a‖ ≤ (R₀ * F.Cq) * F.Q := by linarith only [hqhi, hr.le, hj]
    have hj' : j₀ ≤ (R₀ * F.Cq) * F.Q := by linarith only [hqhi, hr.le, norm_nonneg (P.v a)]
    rw [he]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hv' 2, pow_le_pow_left₀ hj hj' 2,
      sq_nonneg (R₀ * F.Cq * F.Q)]
  have hvel : Real.sqrt (2 * Z.energy a) ≤ C₁ * F.Q := by
    have hC : 0 ≤ C₁ * F.Q := by dsimp [C₁]; positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hC, ?_⟩
    rw [mul_pow]
    exact (show 2 * Z.energy a ≤ (6 * (R₀ * F.Cq) ^ 2) * F.Q ^ 2 by linarith only [heHi]).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C₁]; nlinarith [sq_nonneg (6 * (R₀ * F.Cq) ^ 2)]) (sq_nonneg F.Q))
  have haZ : a ∈ Icc 0 Z.T := hZT.symm ▸ haT
  exact ⟨Z, hZT, hZN, hz, hv, heLow,
    fun t ht => (Z.norm_v_le_sqrt_energy haZ (hZT.symm ▸ ht)).trans hvel,
    (by rw [← hZT]; exact (Z.total_impulse_le haZ).trans hvel)⟩

end PulseProfile
end CoulombR3.Section2
