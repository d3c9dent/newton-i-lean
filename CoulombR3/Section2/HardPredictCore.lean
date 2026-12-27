import CoulombR3.Section2.PulseGeometry

/-! Continuation of the first-moment comparison through the core interval. -/

open Set MeasureTheory
open scoped Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

set_option maxHeartbeats 1200000 in
/-- A first-moment bound valid while the comparison is close continues
through the entire interval when its induced displacement is smaller than
half of the radial lower bound. -/
theorem hardpredict_core_continue_forward
    {a b C_M E₀ A : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1)
    (hCM : 0 ≤ C_M) (hE₀ : 0 ≤ E₀) (_hA : 0 < A)
    {x v g F : ℝ → R3} {r b_wt : ℝ → ℝ}
    (hx : ContinuousOn x (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hr_pos : ∀ t ∈ Icc a b, 0 < r t)
    (hr_lo : ∀ t ∈ Icc a b, A * (t - a) ≤ r t)
    (hsmall : (1 + C_M * Real.exp C_M) * E₀ < A / 2)
    (hv_int : IntervalIntegrable v volume a b) (hF_int : IntervalIntegrable F volume a b)
    (hb_int : IntervalIntegrable b_wt volume a b)
    (hb_nn : ∀ t ∈ Icc a b, 0 ≤ b_wt t)
    (hx_eq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, x t - x s = ∫ u in s..t, v u)
    (hv_eq : ∀ t ∈ Icc a b, v t = v a + (g t - g a) + ∫ u in a..t, F u)
    (hF_le : ∀ t ∈ Icc a b, ‖x t‖ ≤ r t / 2 → ‖F t‖ ≤ b_wt t * ‖x t‖)
    (hx0 : x a = 0) (hv0 : v a = 0)
    (hg_le : ∀ t ∈ Icc a b, ‖g t - g a‖ ≤ E₀)
    (hMa : ∫ t in a..b, |t - a| * b_wt t ≤ C_M) :
    (∀ t ∈ Icc a b, ‖x t‖ < r t / 2) ∧
    (∀ t ∈ Icc a b, ‖v t‖ ≤ (1 + C_M * Real.exp C_M) * E₀) ∧
    (∫ t in a..b, ‖F t‖ ≤ C_M * Real.exp C_M * E₀) := by
  let V := (1 + C_M * Real.exp C_M) * E₀
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hcore (c : ℝ) (hc : c ∈ Icc a b) (hclose : ∀ t ∈ Icc a c, ‖x t‖ ≤ r t / 2) :
      (∀ t ∈ Icc a c, ‖v t‖ ≤ V) ∧
      (∫ t in a..c, ‖F t‖ ≤ C_M * Real.exp C_M * E₀) := by
    have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2
    have hsub' : uIcc a c ⊆ uIcc a b := by
      rw [uIcc_of_le hab, uIcc_of_le hc.1]
      exact hsub
    have haux : IntervalIntegrable (fun t => |t - a| * b_wt t) volume a b :=
      hb_int.continuousOn_mul (continuous_id.sub continuous_const).abs.continuousOn
    have hMa' : ∫ t in a..c, |t - a| * b_wt t ≤ C_M := by
      refine (intervalIntegral.integral_mono_interval le_rfl hc.1 hc.2 ?_ haux).trans hMa
      exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        mul_nonneg (abs_nonneg _) (hb_nn t ⟨ht.1.le, ht.2⟩)
    exact lemma_2_3_hardpredict_core_forward hc.1 (by linarith [hc.2]) hCM hE₀
      (hv_int.mono_set hsub') (hF_int.mono_set hsub') (hb_int.mono_set hsub')
      (fun t ht => hb_nn t (hsub ht)) (fun s hs t ht => hx_eq s (hsub hs) t (hsub ht))
      (fun t ht => hv_eq t (hsub ht)) (fun t ht => hF_le t (hsub ht) (hclose t ht))
      hx0 hv0 (fun t ht => hg_le t (hsub ht)) hMa'
  let e (t : ℝ) := ‖x t‖ - r t / 2
  have he : ContinuousOn e (Icc a b) := hx.norm.sub (hr.div_const 2)
  have hea : e a < 0 := by dsimp [e]; rw [hx0, norm_zero]; linarith [hr_pos a ha]
  let E := {t ∈ Icc a b | 0 ≤ e t}
  have hclose : ∀ t ∈ Icc a b, ‖x t‖ < r t / 2 := by
    by_contra! hf
    obtain ⟨t, ht, ht'⟩ := hf
    have hnonempty : E.Nonempty := ⟨t, ht, sub_nonneg.mpr ht'⟩
    have hclosed : IsClosed E := he.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hcompact : IsCompact E := isCompact_Icc.of_isClosed_subset hclosed (fun _ h => h.1)
    obtain ⟨c, hc, hmin⟩ := hcompact.exists_isMinOn hnonempty continuousOn_id
    have hc' : c ∈ Icc a b := hc.1
    have hac : a < c := by
      refine hc'.1.lt_of_ne ?_
      rintro rfl
      exact (not_le.mpr hea) hc.2
    have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc'.2
    have hzero : e c = 0 := by
      have hval : (0 : ℝ) ∈ Icc (e a) (e c) := ⟨hea.le, hc.2⟩
      have him := intermediate_value_Icc hc'.1 (he.mono hsub) hval
      obtain ⟨u, hu, hzero⟩ := him
      have huE : u ∈ E := ⟨hsub hu, hzero.ge⟩
      have hcu : c ≤ u := hmin huE
      rwa [le_antisymm hcu hu.2]
    have hclose' : ∀ u ∈ Icc a c, ‖x u‖ ≤ r u / 2 := by
      intro u hu
      by_cases heq : u = c
      · subst u
        exact le_of_eq (sub_eq_zero.mp hzero)
      · apply le_of_lt
        by_contra! hge
        exact (not_le.mpr (lt_of_le_of_ne hu.2 heq)) (hmin ⟨hsub hu, sub_nonneg.mpr hge⟩)
    have hv := (hcore c hc' hclose').1
    have hdisp : ‖x c‖ ≤ V * (c - a) := by
      have hxe := hx_eq a ha c hc'
      rw [hx0, sub_zero] at hxe
      rw [hxe]
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a) (b := c) (fun u hu => hv u (by
          rw [uIoc_of_le hc'.1] at hu
          exact ⟨hu.1.le, hu.2⟩))
      rwa [abs_of_nonneg (sub_nonneg.mpr hc'.1)] at hi
    have hlt := mul_lt_mul_of_pos_right hsmall (sub_pos.mpr hac)
    have hr' := hr_lo c hc'
    dsimp [e] at hzero
    linarith only [hdisp, hlt, hr', hzero]
  exact ⟨hclose, hcore b ⟨hab, le_rfl⟩ (fun t ht => (hclose t ht).le)⟩

/-- The actual Coulomb force difference satisfies the coefficient bound
used up to the first exit from the core. -/
theorem hardpredict_coulomb_secant {N : ℝ} (hN : 0 < N) {y z : R3}
    (hy : 0 < ‖y‖) (hclose : ‖y - z‖ ≤ ‖y‖ / 2) :
    ‖(2 / N) • (coulombK y - coulombK z)‖ ≤
      (24 / (N * ‖y‖ ^ 3)) * ‖y - z‖ := by
  have hr : ‖y‖ / 2 ≤ ‖z‖ := by
    have ht : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - z) z
    linarith
  have hz := (half_pos hy).trans_le hr
  have hf := norm_coulombK_sub_le hN (norm_pos_iff.mp hy) (norm_pos_iff.mp hz)
  have h1 : 2 / (N * ‖y‖ * ‖z‖) ≤ 2 / (N * ‖y‖ * (‖y‖ / 2)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hr (by positivity))
  have h2 := add_le_add_right (inv_anti₀ (half_pos hy) hr) ‖y‖⁻¹
  have hk : secantKernel 2 N ‖y‖ ‖z‖ ≤ 12 / (N * ‖y‖ ^ 3) := by
    unfold secantKernel
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
    have hNy := hN.ne'
    have hY := hy.ne'
    field_simp
    ring
  have hforce : (2 / N) • (coulombK y - coulombK z) =
      (2 : ℝ) • (N⁻¹ • (coulombK y - coulombK z)) := by
    rw [smul_smul, div_eq_mul_inv]
  rw [hforce, norm_smul]
  norm_num
  calc
    _ ≤ 2 * (secantKernel 2 N ‖y‖ ‖z‖ * ‖y - z‖) :=
      mul_le_mul_of_nonneg_left hf (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) (by norm_num)).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
/-- Backward continuation, by reflecting time and reversing the two
velocity terms. -/
theorem hardpredict_core_continue_backward
    {a b C_M E₀ A : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1)
    (hCM : 0 ≤ C_M) (hE₀ : 0 ≤ E₀) (hA : 0 < A)
    {x v g F : ℝ → R3} {r b_wt : ℝ → ℝ}
    (hx : ContinuousOn x (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hr_pos : ∀ t ∈ Icc a b, 0 < r t)
    (hr_lo : ∀ t ∈ Icc a b, A * (b - t) ≤ r t)
    (hsmall : (1 + C_M * Real.exp C_M) * E₀ < A / 2)
    (hv_int : IntervalIntegrable v volume a b) (hF_int : IntervalIntegrable F volume a b)
    (hb_int : IntervalIntegrable b_wt volume a b)
    (hb_nn : ∀ t ∈ Icc a b, 0 ≤ b_wt t)
    (hx_eq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, x t - x s = ∫ u in s..t, v u)
    (hv_eq : ∀ t ∈ Icc a b, v t = v b + (g t - g b) + ∫ u in b..t, F u)
    (hF_le : ∀ t ∈ Icc a b, ‖x t‖ ≤ r t / 2 → ‖F t‖ ≤ b_wt t * ‖x t‖)
    (hx0 : x b = 0) (hv0 : v b = 0)
    (hg_le : ∀ t ∈ Icc a b, ‖g t - g b‖ ≤ E₀)
    (hMb : ∫ t in a..b, |t - b| * b_wt t ≤ C_M) :
    (∀ t ∈ Icc a b, ‖x t‖ < r t / 2) ∧
    (∀ t ∈ Icc a b, ‖v t‖ ≤ (1 + C_M * Real.exp C_M) * E₀) ∧
    (∫ t in a..b, ‖F t‖ ≤ C_M * Real.exp C_M * E₀) := by
  let c := 2 * b - a
  let R (t : ℝ) := 2 * b - t
  have hRb : R b = b := by dsimp [R]; ring
  have hRc : R c = a := by dsimp [R, c]; ring
  have hinv (t : ℝ) : R (R t) = t := by dsimp [R]; ring
  have hmap : MapsTo R (Icc b c) (Icc a b) := by
    intro t ht
    exact ⟨by dsimp [R]; linarith [ht.2, show c = 2 * b - a from rfl],
      by dsimp [R]; linarith [ht.1]⟩
  have hmap' : MapsTo R (Icc a b) (Icc b c) := by
    intro t ht
    exact ⟨by dsimp [R]; linarith [ht.2], by dsimp [R, c]; linarith [ht.1]⟩
  have hcont : Continuous R := continuous_const.sub continuous_id
  have hI (f : ℝ → R3) (hf : IntervalIntegrable f volume a b) :
      IntervalIntegrable (fun t => f (R t)) volume b c := by
    have h := hf.comp_sub_left (2 * b)
    change IntervalIntegrable (fun t => f (R t)) volume (R a) (R b) at h
    rw [hRb] at h
    exact h.symm
  have hb' : IntervalIntegrable (fun t => b_wt (R t)) volume b c := by
    have h := hb_int.comp_sub_left (2 * b)
    change IntervalIntegrable (fun t => b_wt (R t)) volume (R a) (R b) at h
    rw [hRb] at h
    exact h.symm
  have hforward := hardpredict_core_continue_forward (a := b) (b := c)
    (A := A) (C_M := C_M) (E₀ := E₀) (x := fun t => x (R t))
    (v := fun t => -v (R t)) (g := fun t => -g (R t)) (F := fun t => F (R t))
    (r := fun t => r (R t)) (b_wt := fun t => b_wt (R t))
    (by dsimp [c]; linarith) (by dsimp [c]; linarith) hCM hE₀ hA
    (hx.comp hcont.continuousOn hmap) (hr.comp hcont.continuousOn hmap)
    (fun t ht => hr_pos _ (hmap ht))
    (fun t ht => by convert hr_lo _ (hmap ht) using 2; dsimp [R]; ring)
    hsmall (hI v hv_int |>.neg) (hI F hF_int) hb' (fun t ht => hb_nn _ (hmap ht))
    (fun s hs t ht => by
      rw [intervalIntegral.integral_neg]
      change _ = -(∫ u in s..t, v (2 * b - u))
      rw [intervalIntegral.integral_comp_sub_left, ← intervalIntegral.integral_symm]
      exact hx_eq _ (hmap hs) _ (hmap ht))
    (fun t ht => by
      rw [hRb]
      have hi := intervalIntegral.integral_comp_sub_left F (2 * b) (a := b) (b := t)
      change (∫ u in b..t, F (R u)) = ∫ u in R t..R b, F u at hi
      rw [hi, hRb, intervalIntegral.integral_symm b (R t), hv_eq _ (hmap ht)]
      abel)
    (fun t ht h => hF_le _ (hmap ht) h) (by rw [hRb, hx0]) (by rw [hRb, hv0, neg_zero])
    (fun t ht => by
      rw [hRb, show -g (R t) - -g b = -(g (R t) - g b) by abel, norm_neg]
      exact hg_le _ (hmap ht))
    (by
      have h := intervalIntegral.integral_comp_sub_left (fun t => |t - b| * b_wt t) (2 * b)
        (a := b) (b := c)
      change (∫ t in b..c, |R t - b| * b_wt (R t)) = ∫ t in R c..R b, |t - b| * b_wt t at h
      rw [hRc, hRb] at h
      refine (le_of_eq ?_).trans hMb
      rw [← h]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [show R t - b = -(t - b) by dsimp [R]; ring, abs_neg])
  obtain ⟨hclose, hvb, hf⟩ := hforward
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
  · simpa only [hinv] using hclose (R t) (hmap' ht)
  · simpa only [hinv, norm_neg] using hvb (R t) (hmap' ht)
  · have h := intervalIntegral.integral_comp_sub_left (fun t => ‖F t‖) (2 * b) (a := b) (b := c)
    change (∫ t in b..c, ‖F (R t)‖) = ∫ t in R c..R b, ‖F t‖ at h
    rw [hRc, hRb] at h
    rwa [h] at hf

set_option maxHeartbeats 1600000 in
/-- Apply both continuation estimates to the actual pair and the Kepler
trajectory matched at the pin. -/
theorem IsolatedPair.hardpredict_physical_core
    (P : IsolatedPair) (Z : KeplerSolution) (hN : Z.N = P.N) {l a b A C_M E₀ : ℝ}
    (hla : l ≤ a) (hab : a ≤ b) (hl : 0 ≤ l) (hb : b ≤ P.s) (hbZ : b ≤ Z.T)
    (hlen : b - l ≤ 1)
    (hy : P.y a = Z.z a) (hv : P.v a = Z.v a)
    (hA : 0 < A) (hCM : 0 ≤ C_M) (hE₀ : 0 ≤ E₀)
    (hr : ∀ t ∈ Icc l b, A * |t - a| ≤ P.r t)
    (hsmall : (1 + C_M * Real.exp C_M) * E₀ < A / 2)
    (hg : ∀ t ∈ Icc l b, ‖P.g t - P.g a + ∫ u in a..t, P.E u‖ ≤ E₀)
    (hM_left : ∫ t in l..a, |t - a| * (24 / (P.N * P.r t ^ 3)) ≤ C_M)
    (hM_right : ∫ t in a..b, |t - a| * (24 / (P.N * P.r t ^ 3)) ≤ C_M) :
    (∀ t ∈ Icc l b, ‖P.y t - Z.z t‖ < P.r t / 2) ∧
    (∀ t ∈ Icc l b, ‖P.v t - Z.v t‖ ≤ (1 + C_M * Real.exp C_M) * E₀) ∧
    (∫ t in l..b, ‖(2 / P.N) • (coulombK (P.y t) - coulombK (Z.z t))‖ ≤
      2 * (C_M * Real.exp C_M * E₀)) := by
  have hP : Icc l b ⊆ Icc 0 P.s := Icc_subset_Icc hl hb
  have hZ : Icc l b ⊆ Icc 0 Z.T := Icc_subset_Icc hl hbZ
  have ha : a ∈ Icc l b := ⟨hla, hab⟩
  have hleft : Icc l a ⊆ Icc l b := Icc_subset_Icc le_rfl hab
  have hright : Icc a b ⊆ Icc l b := Icc_subset_Icc hla le_rfl
  let x (t : ℝ) := P.y t - Z.z t
  let v (t : ℝ) := P.v t - Z.v t
  let G (t : ℝ) := P.g t + ∫ u in a..t, P.E u
  let F (t : ℝ) := (2 / P.N) • (coulombK (P.y t) - coulombK (Z.z t))
  let β (t : ℝ) := 24 / (P.N * P.r t ^ 3)
  have hx : ContinuousOn x (Icc l b) := (P.hy_cont.mono hP).sub (Z.hz_cont.mono hZ)
  have hv' : ContinuousOn v (Icc l b) := (P.hv_cont.mono hP).sub (Z.hv_cont.mono hZ)
  have hco : ContinuousOn F (Icc l b) :=
    ((P.coulombK_y_cont.mono hP).sub (Z.coulombK_z_cont.mono hZ)).const_smul (2 / P.N)
  have hcoeff : ContinuousOn β (Icc l b) :=
    continuousOn_const.div (continuousOn_const.mul ((P.r_cont.mono hP).pow 3))
      (fun t ht => (mul_pos P.hN (pow_pos (P.r_pos (hP ht)) 3)).ne')
  have hGa : G a = P.g a := by simp [G]
  have hnonneg (t : ℝ) (ht : t ∈ Icc l b) : 0 ≤ β t := by
    dsimp [β]
    positivity [P.hN, P.r_pos (hP ht)]
  have hforce (t : ℝ) (ht : t ∈ Icc l b) (hc : ‖x t‖ ≤ P.r t / 2) :
      ‖F t‖ ≤ β t * ‖x t‖ := hardpredict_coulomb_secant P.hN (P.r_pos (hP ht)) hc
  have hx_eq (s : ℝ) (hs : s ∈ Icc l b) (t : ℝ) (ht : t ∈ Icc l b) :
      x t - x s = ∫ u in s..t, v u := by
    have huP : uIcc s t ⊆ Icc 0 P.s := uIcc_subset_Icc (hP hs) (hP ht)
    have huZ : uIcc s t ⊆ Icc 0 Z.T := uIcc_subset_Icc (hZ hs) (hZ ht)
    dsimp only [x, v]
    rw [intervalIntegral.integral_sub ((P.hv_cont.mono huP).intervalIntegrable)
      ((Z.hv_cont.mono huZ).intervalIntegrable), ← P.hy_int s (hP hs) t (hP ht),
      ← Z.hz_int s (hZ hs) t (hZ ht)]
    abel
  have hv_eq (t : ℝ) (ht : t ∈ Icc l b) :
      v t = v a + (G t - G a) + ∫ u in a..t, F u := by
    have huP : uIcc a t ⊆ Icc 0 P.s := uIcc_subset_Icc (hP ha) (hP ht)
    have huZ : uIcc a t ⊆ Icc 0 Z.T := uIcc_subset_Icc (hZ ha) (hZ ht)
    have hiP : IntervalIntegrable (fun u => (2 / P.N) • coulombK (P.y u)) volume a t :=
      ((P.coulombK_y_cont.const_smul (2 / P.N)).mono huP).intervalIntegrable
    have hiZ : IntervalIntegrable (fun u => (2 / Z.N) • coulombK (Z.z u)) volume a t :=
      ((Z.coulombK_z_cont.const_smul (2 / Z.N)).mono huZ).intervalIntegrable
    have hiE : IntervalIntegrable P.E volume a t := P.hE_int.mono_set (by rwa [uIcc_of_le P.hs])
    have hPu := P.hu_int a (hP ha) t (hP ht)
    rw [intervalIntegral.integral_add hiP hiE] at hPu
    have hZv := Z.hv_int a (hZ ha) t (hZ ht)
    rw [hN] at hZv hiZ
    simp only [v, F, smul_sub]
    rw [intervalIntegral.integral_sub hiP hiZ, ← hZv, hGa,
      P.hv_eq a (hP ha), P.hv_eq t (hP ht)]
    rw [sub_eq_iff_eq_add] at hPu
    rw [hPu]
    dsimp [G]
    abel
  have hg' (t : ℝ) (ht : t ∈ Icc l b) : ‖G t - G a‖ ≤ E₀ := by
    rw [hGa]
    convert hg t ht using 2
    dsimp [G]
    abel
  have hx0 : x a = 0 := sub_eq_zero.mpr hy
  have hv0 : v a = 0 := sub_eq_zero.mpr hv
  obtain ⟨hrightClose, hrightV, hrightF⟩ := hardpredict_core_continue_forward
    hab (by linarith) hCM hE₀ hA (hx.mono hright) (P.r_cont.mono (hright.trans hP))
    (fun t ht => P.r_pos (hP (hright ht))) (fun t ht => by
      simpa only [abs_of_nonneg (sub_nonneg.mpr ht.1)] using hr t (hright ht))
    hsmall ((hv'.mono hright).intervalIntegrable_of_Icc hab)
    ((hco.mono hright).intervalIntegrable_of_Icc hab) ((hcoeff.mono hright).intervalIntegrable_of_Icc hab)
    (fun t ht => hnonneg t (hright ht)) (fun s hs t ht => hx_eq s (hright hs) t (hright ht))
    (fun t ht => hv_eq t (hright ht)) (fun t ht => hforce t (hright ht))
    hx0 hv0 (fun t ht => hg' t (hright ht)) hM_right
  obtain ⟨hleftClose, hleftV, hleftF⟩ := hardpredict_core_continue_backward
    hla (by linarith) hCM hE₀ hA (hx.mono hleft) (P.r_cont.mono (hleft.trans hP))
    (fun t ht => P.r_pos (hP (hleft ht))) (fun t ht => by
      simpa only [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] using hr t (hleft ht))
    hsmall ((hv'.mono hleft).intervalIntegrable_of_Icc hla)
    ((hco.mono hleft).intervalIntegrable_of_Icc hla) ((hcoeff.mono hleft).intervalIntegrable_of_Icc hla)
    (fun t ht => hnonneg t (hleft ht)) (fun s hs t ht => hx_eq s (hleft hs) t (hleft ht))
    (fun t ht => hv_eq t (hleft ht)) (fun t ht => hforce t (hleft ht))
    hx0 hv0 (fun t ht => hg' t (hleft ht)) hM_left
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
  · exact (le_total t a).elim (fun h => hleftClose _ ⟨ht.1, h⟩) (fun h => hrightClose _ ⟨h, ht.2⟩)
  · exact (le_total t a).elim (fun h => hleftV _ ⟨ht.1, h⟩) (fun h => hrightV _ ⟨h, ht.2⟩)
  · change (∫ t in l..b, ‖F t‖) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hco.norm.mono hleft).intervalIntegrable_of_Icc hla)
      ((hco.norm.mono hright).intervalIntegrable_of_Icc hab)]
    linarith only [hleftF, hrightF]

end CoulombR3.Section2
