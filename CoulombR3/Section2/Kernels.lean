import CoulombR3.Section1.Probe
import CoulombR3.Section1.RadialIntegral

/-!
# Section 2.1: Integrals along paths in a graph (`s:kernels`)

This file formalizes Section 2.1 ("Integrals along paths in a graph") of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*:

1. **Lemma `l:separation`** (`lemma_2_1_separation` and `two_time_lintegral_le`):
   under `∫_0^T (t + Tbar) D0(t) dt ≤ 1/16`, the separation of two trajectories with the same
   position at time `a` stays within `|b - a| |v| / 15` of free ballistic separation `(b - a) v`,
   yielding the expanding-map volume bound and the two-time joint density bound `C |t - t'|⁻³`
   (`eq:twotime`).
2. **Lemma `l:two`** (`WTest`, `BTest`, `lemma_2_2_Wone`, `lemma_2_2_WB2`, `lemma_2_2_WW`,
   `lemma_2_2_mixed`): one-vertex integration rules for the test functionals `W_{p,q}` and `B_λ`.
3. **Lemma `l:path`** (`lemma_2_3_path`, `lemma_2_3_path_ge_three`): iterated path-integral bounds
   along chains of `d - 1` independent characteristics (`d ≥ 2`).
4. **A later encounter** (`later_encounter_measure_le`, `eq:hitcost`): dyadic covering bound
   `μ {u | ∃ t ∈ I, ‖X_u(t) - Z(t)‖ ≤ p} ≤ C A p / D` for velocity measures with `μ(B_r) ≤ A r²`.
-/

open scoped BigOperators ENNReal MeasureTheory
open MeasureTheory ProbabilityTheory Set

namespace CoulombR3
namespace Section2

open CoulombR3.Section1

/-! ### Part 1: Lemma `l:separation` (`eq:lowerflow`) and expanding-map volume bound (`eq:twotime`) -/

/-- Double-integral Fubini bound for a nonnegative integrable function `g` on `[a, t]` (`a ≤ t`):
`∫ u in a..t, ∫ s in a..u, g s ≤ ∫ s in a..t, (t - s) * g s` (in fact equality). -/
lemma double_integral_eq_weighted_forward {a t : ℝ} (hat : a ≤ t) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc a t) volume) :
    ∫ u in a..t, (∫ s in a..u, g s) = ∫ s in a..t, (t - s) * g s := by
  -- Use Fubini on `Ioc a t ×ˢ Ioc a t` with the triangle indicator `s ≤ u`.
  let Tset : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioc a t ∧ p.2 ∈ Ioc a t ∧ p.2 ≤ p.1}
  have hT_meas : MeasurableSet Tset :=
    (measurableSet_Ioc.preimage measurable_fst).inter
      ((measurableSet_Ioc.preimage measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
  have hg_Ioc : IntegrableOn g (Ioc a t) volume := hg.mono_set Ioc_subset_Icc_self
  have hprod_int : Integrable (Tset.indicator (fun p : ℝ × ℝ => g p.2)) (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × ℝ => g p.2) ((volume.restrict (Ioc a t)).prod (volume.restrict (Ioc a t))) := by
      have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc a t)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      simpa using hconst.mul_prod hg_Ioc
    have h2 : Integrable ((Ioc a t ×ˢ Ioc a t).indicator (fun p : ℝ × ℝ => g p.2)) (volume.prod volume) := by
      rw [Measure.prod_restrict] at h1
      exact (integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc)).mpr h1
    have hsub : Tset ⊆ Ioc a t ×ˢ Ioc a t := fun p hp => ⟨hp.1, hp.2.1⟩
    have h3 : Tset.indicator (fun p : ℝ × ℝ => g p.2) =
        Tset.indicator ((Ioc a t ×ˢ Ioc a t).indicator (fun p : ℝ × ℝ => g p.2)) := by
      funext p; by_cases hp : p ∈ Tset
      · simp [hp, hsub hp]
      · simp [hp]
    rw [h3]
    exact h2.indicator hT_meas
  have hL : ∫ p, Tset.indicator (fun p : ℝ × ℝ => g p.2) p ∂(volume.prod volume) =
      ∫ u in a..t, (∫ s in a..u, g s) := by
    rw [integral_prod _ hprod_int, intervalIntegral.integral_of_le hat,
      ← integral_indicator measurableSet_Ioc]
    congr 1; funext u
    by_cases hu : u ∈ Ioc a t
    · rw [Set.indicator_of_mem hu, intervalIntegral.integral_of_le hu.1.le,
        ← integral_indicator measurableSet_Ioc]
      congr 1; funext s
      by_cases hs : s ∈ Ioc a u
      · have hsT : (u, s) ∈ Tset := ⟨hu, ⟨hs.1, hs.2.trans hu.2⟩, hs.2⟩
        simp [hs, hsT]
      · have hsT : (u, s) ∉ Tset := fun h => hs ⟨h.2.1.1, h.2.2⟩
        simp [hs, hsT]
    · rw [Set.indicator_of_notMem hu]
      have hzero : ∀ s, Tset.indicator (fun p : ℝ × ℝ => g p.2) (u, s) = 0 := by
        intro s; have : (u, s) ∉ Tset := fun h => hu h.1; simp [this]
      simp [hzero]
  have hR : ∫ p, Tset.indicator (fun p : ℝ × ℝ => g p.2) p ∂(volume.prod volume) =
      ∫ s in a..t, (t - s) * g s := by
    rw [integral_prod_symm _ hprod_int, intervalIntegral.integral_of_le hat,
      ← integral_indicator measurableSet_Ioc]
    congr 1; funext s
    by_cases hs : s ∈ Ioc a t
    · rw [Set.indicator_of_mem hs]
      have hfun : (fun u => Tset.indicator (fun p : ℝ × ℝ => g p.2) (u, s)) =
          (Icc s t).indicator (fun _ => g s) := by
        funext u
        by_cases hu : u ∈ Icc s t
        · have huT : (u, s) ∈ Tset := ⟨⟨lt_of_lt_of_le hs.1 hu.1, hu.2⟩, hs, hu.1⟩
          simp [hu, huT]
        · have huT : (u, s) ∉ Tset := fun h => hu ⟨h.2.2, h.1.2⟩
          simp [hu, huT]
      rw [hfun, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)]
    · rw [Set.indicator_of_notMem hs]
      have hzero : ∀ u, Tset.indicator (fun p : ℝ × ℝ => g p.2) (u, s) = 0 := by
        intro u; have : (u, s) ∉ Tset := fun h => hs h.2.1; simp [this]
      simp [hzero]
  exact hL.symm.trans hR

/-- **Lemma `l:separation` (Part 1, `eq:lowerflow`)**: under `∫_0^T (t + Tbar) D0(t) dt ≤ 1/16`,
if `y` has `y(a) = 0`, `y'(a) = v`, and `‖y''(s)‖ ≤ D0(s) ‖y(s)‖` on `uIcc a b ⊆ [-Tbar, T]`, then
`‖y b - (b - a) • v‖ ≤ |b - a| * ‖v‖ / 15`. -/
theorem lemma_2_1_separation
    {Tbar T : ℝ} (hTbar : 0 < Tbar) (hTbar_le : Tbar ≤ T) (_hT1 : T ≤ 1)
    {D0 : ℝ → ℝ} (hD0_nn : ∀ t, 0 ≤ D0 t) (hD0_zero : ∀ t < 0, D0 t = 0)
    (hD0_int : IntegrableOn D0 (Icc (0 : ℝ) T) volume)
    (hfield : ∫ t in Icc (0 : ℝ) T, (t + Tbar) * D0 t ≤ 1 / 16)
    {a b : ℝ} (ha : a ∈ Icc (-Tbar) T) (hb : b ∈ Icc (-Tbar) T)
    {y y' y'' : ℝ → R3} {v : R3}
    (hy_cont : ContinuousOn y (uIcc a b))
    (hy'_cont : ContinuousOn y' (uIcc a b))
    (hy''_int : IntervalIntegrable y'' volume a b)
    (hya : y a = 0) (hy'a : y' a = v)
    (hy_ode : ∀ t ∈ uIcc a b, y t - y a = ∫ u in a..t, y' u)
    (hy'_ode : ∀ t ∈ uIcc a b, y' t - y' a = ∫ s in a..t, y'' s)
    (hbound : ∀ s ∈ uIcc a b, ‖y'' s‖ ≤ D0 s * ‖y s‖) :
    ‖y b - (b - a) • v‖ ≤ |b - a| * ‖v‖ / 15 := by
  by_cases hab : a = b
  · subst hab; simp [hya]
  -- `D0` is integrable on `Icc (-Tbar) T` since `D0 = 0` on `[-Tbar, 0)`.
  have hD0_ext : IntegrableOn D0 (Icc (-Tbar) T) volume := by
    have hsplit : Icc (-Tbar) T = Ico (-Tbar) 0 ∪ Icc (0 : ℝ) T := by
      ext x; simp only [mem_Icc, mem_union, mem_Ico]
      constructor
      · intro ⟨h1, h2⟩; by_cases hx : x < 0; exact Or.inl ⟨h1, hx⟩; exact Or.inr ⟨le_of_not_gt hx, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, h2.le.trans (hTbar.le.trans hTbar_le)⟩; exact ⟨by linarith, h2⟩
    rw [hsplit]
    refine IntegrableOn.union ?_ hD0_int
    refine (integrableOn_zero (s := Ico (-Tbar) 0) (μ := volume)).congr_fun ?_ measurableSet_Ico
    intro x hx; exact (hD0_zero x hx.2).symm
  have hD0_wt_int : IntegrableOn (fun s => (s + Tbar) * D0 s) (Icc (-Tbar) T) volume := by
    have hcont : ContinuousOn (fun s : ℝ => s + Tbar) (Icc (-Tbar) T) := continuousOn_id.add continuousOn_const
    exact hD0_ext.bdd_mul (c := T + Tbar) (hcont.aestronglyMeasurable measurableSet_Icc)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2])
  have hfield_ext : ∫ s in Icc (-Tbar) T, (s + Tbar) * D0 s ≤ 1 / 16 := by
    have hsplit : Icc (-Tbar) T = Ico (-Tbar) 0 ∪ Icc (0 : ℝ) T := by
      ext x; simp only [mem_Icc, mem_union, mem_Ico]
      constructor
      · intro ⟨h1, h2⟩; by_cases hx : x < 0; exact Or.inl ⟨h1, hx⟩; exact Or.inr ⟨le_of_not_gt hx, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, h2.le.trans (hTbar.le.trans hTbar_le)⟩; exact ⟨by linarith, h2⟩
    have hdisj : Disjoint (Ico (-Tbar) 0) (Icc (0 : ℝ) T) := by
      rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
    rw [hsplit, setIntegral_union hdisj measurableSet_Icc
      (hD0_wt_int.mono_set (by rw [hsplit]; exact Set.subset_union_left))
      (hD0_wt_int.mono_set (by rw [hsplit]; exact Set.subset_union_right))]
    have hzero : ∫ s in Ico (-Tbar) 0, (s + Tbar) * D0 s = 0 := by
      rw [setIntegral_eq_zero_of_forall_eq_zero]; intro s hs; rw [hD0_zero s hs.2, mul_zero]
    rw [hzero, zero_add]
    exact hfield
  -- Define `M = sSup {‖y t‖ / |t - a| | t ∈ uIcc a b ∧ t ≠ a}`.
  let S_M : Set ℝ := {x : ℝ | ∃ t ∈ uIcc a b, t ≠ a ∧ x = ‖y t‖ / |t - a|}
  have hS_ne : S_M.Nonempty := ⟨‖y b‖ / |b - a|, b, right_mem_uIcc, Ne.symm hab, rfl⟩
  have hS_bdd : BddAbove S_M := by
    obtain ⟨C', hC'⟩ := isCompact_uIcc.exists_bound_of_continuousOn hy'_cont
    refine ⟨max C' 0, ?_⟩
    rintro _ ⟨t, ht, hta, rfl⟩
    have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc ht
    have hyt : y t = ∫ u in a..t, y' u := by simpa [hya] using hy_ode t ht
    have hnorm : ‖y t‖ ≤ max C' 0 * |t - a| := by
      rw [hyt]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t) (C := max C' 0)
        (f := y') fun u hu => (hC' u (hsub (uIoc_subset_uIcc hu))).trans (le_max_left _ _)
      simpa [mul_comm] using h1
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hta))).mpr hnorm
  let M : ℝ := sSup S_M
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ ‖y b‖ / |b - a| := div_nonneg (norm_nonneg _) (abs_nonneg _)
    exact h0.trans (le_csSup hS_bdd ⟨b, right_mem_uIcc, Ne.symm hab, rfl⟩)
  have hy_le_M : ∀ t ∈ uIcc a b, ‖y t‖ ≤ M * |t - a| := by
    intro t ht
    by_cases hta : t = a
    · subst hta; simp [hya]
    · have hle : ‖y t‖ / |t - a| ≤ M := le_csSup hS_bdd ⟨t, ht, hta, rfl⟩
      exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hta))).mp hle
  -- Key estimate: for every `t ∈ uIcc a b`, `‖y t - (t - a) • v‖ ≤ (M / 16) * |t - a|`.
  have hmain : ∀ t ∈ uIcc a b, ‖y t - (t - a) • v‖ ≤ (M / 16) * |t - a| := by
    intro t ht
    by_cases hta : t = a
    · subst hta; simp [hya]
    have hsub_ab : uIcc a b ⊆ Icc (-Tbar) T := uIcc_subset_Icc ha hb
    have hsub_at : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc ht
    have hdiff_eq : y t - (t - a) • v = ∫ u in a..t, (y' u - v) := by
      have h1 : y t = ∫ u in a..t, y' u := by simpa [hya] using hy_ode t ht
      have h2 : (t - a) • v = ∫ _u in a..t, v := by rw [intervalIntegral.integral_const]
      rw [h1, h2, intervalIntegral.integral_sub ((hy'_cont.mono hsub_at).intervalIntegrable) intervalIntegrable_const]
    have hinner : ∀ u ∈ uIcc a t, ‖y' u - v‖ ≤ |∫ s in a..u, M * |s - a| * D0 s| := by
      intro u hu
      have hsub_au : uIcc a u ⊆ uIcc a b := (uIcc_subset_uIcc left_mem_uIcc hu).trans hsub_at
      have hy''_au : IntervalIntegrable y'' volume a u := hy''_int.mono_set hsub_au
      have hD0_au : IntervalIntegrable (fun s => M * |s - a| * D0 s) volume a u := by
        have h1 : IntegrableOn (fun s => M * |s - a| * D0 s) (uIcc a u) volume := by
          have hD0_u : IntegrableOn D0 (uIcc a u) volume := hD0_ext.mono_set (hsub_au.trans hsub_ab)
          have hcont : ContinuousOn (fun s : ℝ => M * |s - a|) (uIcc a u) :=
            continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs
          obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont
          exact hD0_u.bdd_mul (hcont.aestronglyMeasurable measurableSet_uIcc)
            (ae_restrict_of_forall_mem measurableSet_uIcc fun s hs => hK s hs)
        exact h1.intervalIntegrable
      have hpt : ∀ s ∈ uIcc a u, ‖y'' s‖ ≤ M * |s - a| * D0 s := by
        intro s hs
        have h1 := hbound s (hsub_au hs)
        have h2 := hy_le_M s (hsub_au hs)
        calc ‖y'' s‖ ≤ D0 s * ‖y s‖ := h1
          _ ≤ D0 s * (M * |s - a|) := mul_le_mul_of_nonneg_left h2 (hD0_nn s)
          _ = M * |s - a| * D0 s := by ring
      rw [← hy'a, hy'_ode u (hsub_at hu)]
      rcases le_total a u with hau | hua
      · have hnn : 0 ≤ ∫ s in a..u, M * |s - a| * D0 s :=
          intervalIntegral.integral_nonneg hau fun s _ => mul_nonneg (mul_nonneg hM_nn (abs_nonneg _)) (hD0_nn s)
        rw [abs_of_nonneg hnn]
        calc ‖∫ s in a..u, y'' s‖ ≤ ∫ s in a..u, ‖y'' s‖ := intervalIntegral.norm_integral_le_integral_norm hau
          _ ≤ ∫ s in a..u, M * |s - a| * D0 s :=
              intervalIntegral.integral_mono_on hau hy''_au.norm hD0_au fun s hs => hpt s (by rwa [uIcc_of_le hau])
      · rw [intervalIntegral.integral_symm u a, norm_neg, intervalIntegral.integral_symm u a, abs_neg]
        have hnn : 0 ≤ ∫ s in u..a, M * |s - a| * D0 s :=
          intervalIntegral.integral_nonneg hua fun s _ => mul_nonneg (mul_nonneg hM_nn (abs_nonneg _)) (hD0_nn s)
        rw [abs_of_nonneg hnn]
        calc ‖∫ s in u..a, y'' s‖ ≤ ∫ s in u..a, ‖y'' s‖ := intervalIntegral.norm_integral_le_integral_norm hua
          _ ≤ ∫ s in u..a, M * |s - a| * D0 s :=
              intervalIntegral.integral_mono_on hua hy''_au.symm.norm hD0_au.symm fun s hs =>
                hpt s (by rwa [uIcc_of_ge hua])
    -- Integrate `hinner` over `u ∈ a..t` in both time directions (`a ≤ t` and `t ≤ a`).
    have hD0_at : IntegrableOn (fun s => M * |s - a| * D0 s) (uIcc a t) volume := by
      have hD0_u : IntegrableOn D0 (uIcc a t) volume := hD0_ext.mono_set (hsub_at.trans hsub_ab)
      have hcont : ContinuousOn (fun s : ℝ => M * |s - a|) (uIcc a t) :=
        continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs
      obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont
      exact hD0_u.bdd_mul (hcont.aestronglyMeasurable measurableSet_uIcc)
        (ae_restrict_of_forall_mem measurableSet_uIcc fun s hs => hK s hs)
    rcases lt_or_gt_of_ne hta with hlt | hgt
    · -- Backward case: `t < a`.
      have ht_mem : t ∈ Icc (-Tbar) T := hsub_ab ht
      have hinner_int : IntervalIntegrable (fun u => ∫ s in u..a, M * |s - a| * D0 s) volume t a := by
        have hcont : ContinuousOn (fun u => ∫ s in u..a, M * |s - a| * D0 s) (Icc t a) := by
          have h1 := intervalIntegral.continuousOn_primitive_interval'
            (hD0_at.intervalIntegrable.symm) right_mem_uIcc
          have h2 : ContinuousOn (fun u => -∫ s in a..u, M * |s - a| * D0 s) (Icc t a) := by
            rw [uIcc_of_le hlt.le] at h1; exact h1.neg
          refine h2.congr fun u _ => by rw [intervalIntegral.integral_symm]
        exact hcont.intervalIntegrable_of_Icc hlt.le
      have h1 : ‖y t - (t - a) • v‖ ≤ ∫ u in t..a, (∫ s in u..a, M * |s - a| * D0 s) := by
        rw [hdiff_eq, intervalIntegral.integral_symm t a, norm_neg]
        calc ‖∫ u in t..a, (y' u - v)‖ ≤ ∫ u in t..a, ‖y' u - v‖ :=
              intervalIntegral.norm_integral_le_integral_norm hlt.le
          _ ≤ ∫ u in t..a, (∫ s in u..a, M * |s - a| * D0 s) := by
              refine intervalIntegral.integral_mono_on hlt.le
                (((hy'_cont.mono hsub_at).sub continuousOn_const).intervalIntegrable.symm.norm) hinner_int fun u hu => ?_
              have h2 := hinner u (by rwa [uIcc_of_ge hlt.le])
              rw [intervalIntegral.integral_symm u a, abs_neg,
                abs_of_nonneg (intervalIntegral.integral_nonneg hu.2 fun s _ =>
                  mul_nonneg (mul_nonneg hM_nn (abs_nonneg _)) (hD0_nn s))] at h2
              exact h2
      -- Swap order of integration on `t ≤ u ≤ s ≤ a` via time reflection `u' = -u`.
      have hswap : ∫ u in t..a, (∫ s in u..a, M * |s - a| * D0 s) =
          ∫ s in t..a, (s - t) * (M * |s - a| * D0 s) := by
        let g_rev : ℝ → ℝ := fun x => M * |(-x) - a| * D0 (-x)
        have hg_rev : IntegrableOn g_rev (Icc (-a) (-t)) volume := by
          have hD0_ta : IntegrableOn (fun s => M * |s - a| * D0 s) (Icc t a) volume := by
            rwa [uIcc_of_ge hlt.le] at hD0_at
          have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
            (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun s => M * |s - a| * D0 s) (s := Icc t a)
          have hpre : (Neg.neg ⁻¹' Icc t a : Set ℝ) = Icc (-a) (-t) := by
            ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          rw [hpre] at hcomp
          exact hcomp.mpr hD0_ta
        have hfub := double_integral_eq_weighted_forward (neg_le_neg hlt.le) hg_rev
        have hL_eq : ∫ u in (-a)..(-t), (∫ s in (-a)..u, g_rev s) =
            ∫ u in t..a, (∫ s in u..a, M * |s - a| * D0 s) := by
          have h1 := intervalIntegral.integral_comp_neg (a := -a) (b := -t) (f := fun u => ∫ s in u..a, M * |s - a| * D0 s)
          simp only [neg_neg] at h1
          rw [← h1]
          refine intervalIntegral.integral_congr fun u _ => ?_
          have h2 := intervalIntegral.integral_comp_neg (a := -a) (b := u) (f := fun s => M * |s - a| * D0 s)
          simp only [neg_neg] at h2
          exact h2
        have hR_eq : ∫ s in (-a)..(-t), ((-t) - s) * g_rev s =
            ∫ s in t..a, (s - t) * (M * |s - a| * D0 s) := by
          have h1 := intervalIntegral.integral_comp_neg (a := -a) (b := -t) (f := fun s => (s - t) * (M * |s - a| * D0 s))
          simp only [neg_neg] at h1
          rw [← h1]
          refine intervalIntegral.integral_congr fun s _ => ?_
          dsimp [g_rev]; ring_nf
        rw [← hL_eq, hfub, hR_eq]
      have hbound_wt : ∫ s in t..a, (s - t) * (M * |s - a| * D0 s) ≤
          (M * |t - a|) * ∫ s in Icc (-Tbar) T, (s + Tbar) * D0 s := by
        rw [intervalIntegral.integral_of_le hlt.le, setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_const_mul]
        have hta_sub : Icc t a ⊆ Icc (-Tbar) T := by rw [← uIcc_of_ge hlt.le]; exact hsub_at.trans hsub_ab
        have h1 : ∫ s in Icc t a, (s - t) * (M * |s - a| * D0 s) ≤
            ∫ s in Icc t a, (M * |t - a|) * ((s + Tbar) * D0 s) := by
          refine setIntegral_mono_on ?_ ((hD0_wt_int.mono_set hta_sub).const_mul (M * |t - a|)) measurableSet_Icc fun s hs => ?_
          · have hD0_ta : IntegrableOn (fun s => M * |s - a| * D0 s) (Icc t a) volume := by
              rwa [uIcc_of_ge hlt.le] at hD0_at
            exact hD0_ta.bdd_mul (c := a - t) ((continuousOn_id.sub continuousOn_const).aestronglyMeasurable measurableSet_Icc)
              (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2])
          · have hsa : |s - a| ≤ |t - a| := by
              rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_neg (sub_neg.mpr hlt)]; linarith [hs.1]
            have hst : s - t ≤ s + Tbar := by linarith [ht_mem.1]
            have hst_nn : 0 ≤ s - t := sub_nonneg.mpr hs.1
            calc (s - t) * (M * |s - a| * D0 s)
                = (M * |s - a|) * ((s - t) * D0 s) := by ring
              _ ≤ (M * |t - a|) * ((s + Tbar) * D0 s) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hsa hM_nn)
                    (mul_le_mul_of_nonneg_right hst (hD0_nn s))
                    (mul_nonneg hst_nn (hD0_nn s)) (by positivity)
        have h2 : ∫ s in Icc t a, (M * |t - a|) * ((s + Tbar) * D0 s) ≤
            ∫ s in Icc (-Tbar) T, (M * |t - a|) * ((s + Tbar) * D0 s) :=
          setIntegral_mono_set (hD0_wt_int.const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Icc fun s hs =>
              mul_nonneg (by positivity) (mul_nonneg (by linarith [hs.1]) (hD0_nn s)))
            hta_sub.eventuallySubset
        exact h1.trans h2
      calc ‖y t - (t - a) • v‖
          ≤ ∫ u in t..a, (∫ s in u..a, M * |s - a| * D0 s) := h1
        _ = ∫ s in t..a, (s - t) * (M * |s - a| * D0 s) := hswap
        _ ≤ (M * |t - a|) * ∫ s in Icc (-Tbar) T, (s + Tbar) * D0 s := hbound_wt
        _ ≤ (M * |t - a|) * (1 / 16) := mul_le_mul_of_nonneg_left hfield_ext (by positivity)
        _ = (M / 16) * |t - a| := by ring
    · -- Forward case: `a < t`.
      have hinner_int : IntervalIntegrable (fun u => ∫ s in a..u, M * |s - a| * D0 s) volume a t := by
        have hcont : ContinuousOn (fun u => ∫ s in a..u, M * |s - a| * D0 s) (Icc a t) := by
          have h1 := intervalIntegral.continuousOn_primitive_interval'
            hD0_at.intervalIntegrable left_mem_uIcc
          rwa [uIcc_of_le hgt.le] at h1
        exact hcont.intervalIntegrable_of_Icc hgt.le
      have h1 : ‖y t - (t - a) • v‖ ≤ ∫ u in a..t, (∫ s in a..u, M * |s - a| * D0 s) := by
        rw [hdiff_eq]
        calc ‖∫ u in a..t, (y' u - v)‖ ≤ ∫ u in a..t, ‖y' u - v‖ :=
              intervalIntegral.norm_integral_le_integral_norm hgt.le
          _ ≤ ∫ u in a..t, (∫ s in a..u, M * |s - a| * D0 s) := by
              refine intervalIntegral.integral_mono_on hgt.le
                (((hy'_cont.mono hsub_at).sub continuousOn_const).intervalIntegrable.norm) hinner_int fun u hu => ?_
              have h2 := hinner u (by rwa [uIcc_of_le hgt.le])
              rwa [abs_of_nonneg (intervalIntegral.integral_nonneg hu.1 fun s _ =>
                mul_nonneg (mul_nonneg hM_nn (abs_nonneg _)) (hD0_nn s))] at h2
      have hD0_at' : IntegrableOn (fun s => M * |s - a| * D0 s) (Icc a t) volume := by
        rwa [uIcc_of_le hgt.le] at hD0_at
      have hswap := double_integral_eq_weighted_forward hgt.le hD0_at'
      have hbound_wt : ∫ s in a..t, (t - s) * (M * |s - a| * D0 s) ≤
          (M * |t - a|) * ∫ s in Icc (-Tbar) T, (s + Tbar) * D0 s := by
        rw [intervalIntegral.integral_of_le hgt.le, setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_const_mul]
        have hat_sub : Icc a t ⊆ Icc (-Tbar) T := by rw [← uIcc_of_le hgt.le]; exact hsub_at.trans hsub_ab
        have h1 : ∫ s in Icc a t, (t - s) * (M * |s - a| * D0 s) ≤
            ∫ s in Icc a t, (M * |t - a|) * ((s + Tbar) * D0 s) := by
          refine setIntegral_mono_on ?_ ((hD0_wt_int.mono_set hat_sub).const_mul (M * |t - a|)) measurableSet_Icc fun s hs => ?_
          · exact hD0_at'.bdd_mul (c := t - a) ((continuousOn_const.sub continuousOn_id).aestronglyMeasurable measurableSet_Icc)
              (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1])
          · have hts : t - s ≤ |t - a| := by
              rw [abs_of_pos (sub_pos.mpr hgt)]; linarith [hs.1]
            have hsa : |s - a| ≤ s + Tbar := by
              rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [ha.1]
            have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
            calc (t - s) * (M * |s - a| * D0 s)
                = (M * (t - s)) * (|s - a| * D0 s) := by ring
              _ ≤ (M * |t - a|) * ((s + Tbar) * D0 s) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hts hM_nn)
                    (mul_le_mul_of_nonneg_right hsa (hD0_nn s))
                    (mul_nonneg (abs_nonneg _) (hD0_nn s)) (by positivity)
        have h2 : ∫ s in Icc a t, (M * |t - a|) * ((s + Tbar) * D0 s) ≤
            ∫ s in Icc (-Tbar) T, (M * |t - a|) * ((s + Tbar) * D0 s) :=
          setIntegral_mono_set (hD0_wt_int.const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Icc fun s hs =>
              mul_nonneg (by positivity) (mul_nonneg (by linarith [hs.1]) (hD0_nn s)))
            hat_sub.eventuallySubset
        exact h1.trans h2
      calc ‖y t - (t - a) • v‖
          ≤ ∫ u in a..t, (∫ s in a..u, M * |s - a| * D0 s) := h1
        _ = ∫ s in a..t, (t - s) * (M * |s - a| * D0 s) := hswap
        _ ≤ (M * |t - a|) * ∫ s in Icc (-Tbar) T, (s + Tbar) * D0 s := hbound_wt
        _ ≤ (M * |t - a|) * (1 / 16) := mul_le_mul_of_nonneg_left hfield_ext (by positivity)
        _ = (M / 16) * |t - a| := by ring
  -- Deduce `M ≤ ‖v‖ + M / 16`, hence `M ≤ 16 * ‖v‖ / 15`, and conclude.
  have hM_le : M ≤ ‖v‖ + M / 16 := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨t, ht, hta, rfl⟩
    have h1 := hmain t ht
    have htri : ‖y t‖ ≤ ‖(t - a) • v‖ + ‖y t - (t - a) • v‖ := by
      have h := norm_add_le ((t - a) • v) (y t - (t - a) • v)
      have heq : (t - a) • v + (y t - (t - a) • v) = y t := by abel
      rwa [heq] at h
    rw [norm_smul, Real.norm_eq_abs] at htri
    have hpos : 0 < |t - a| := abs_pos.mpr (sub_ne_zero.mpr hta)
    rw [div_le_iff₀ hpos]
    linarith
  have hM_bound : M ≤ 16 * ‖v‖ / 15 := by linarith
  have hb_main := hmain b right_mem_uIcc
  have : (M / 16) * |b - a| ≤ |b - a| * ‖v‖ / 15 := by
    nlinarith [abs_nonneg (b - a)]
  linarith

/-- Lower bound on separation immediate from `lemma_2_1_separation`:
`(14 / 15) * |b - a| * ‖v‖ ≤ ‖y b‖`. -/
lemma lemma_2_1_lower_sep
    {Tbar T : ℝ} (hTbar : 0 < Tbar) (hTbar_le : Tbar ≤ T) (hT1 : T ≤ 1)
    {D0 : ℝ → ℝ} (hD0_nn : ∀ t, 0 ≤ D0 t) (hD0_zero : ∀ t < 0, D0 t = 0)
    (hD0_int : IntegrableOn D0 (Icc (0 : ℝ) T) volume)
    (hfield : ∫ t in Icc (0 : ℝ) T, (t + Tbar) * D0 t ≤ 1 / 16)
    {a b : ℝ} (ha : a ∈ Icc (-Tbar) T) (hb : b ∈ Icc (-Tbar) T)
    {y y' y'' : ℝ → R3} {v : R3}
    (hy_cont : ContinuousOn y (uIcc a b))
    (hy'_cont : ContinuousOn y' (uIcc a b))
    (hy''_int : IntervalIntegrable y'' volume a b)
    (hya : y a = 0) (hy'a : y' a = v)
    (hy_ode : ∀ t ∈ uIcc a b, y t - y a = ∫ u in a..t, y' u)
    (hy'_ode : ∀ t ∈ uIcc a b, y' t - y' a = ∫ s in a..t, y'' s)
    (hbound : ∀ s ∈ uIcc a b, ‖y'' s‖ ≤ D0 s * ‖y s‖) :
    (14 / 15 : ℝ) * |b - a| * ‖v‖ ≤ ‖y b‖ := by
  have h1 := lemma_2_1_separation hTbar hTbar_le hT1 hD0_nn hD0_zero hD0_int hfield
    ha hb hy_cont hy'_cont hy''_int hya hy'a hy_ode hy'_ode hbound
  have htri : ‖(b - a) • v‖ - ‖y b‖ ≤ ‖y b - (b - a) • v‖ := by
    have h := norm_add_le (y b) ((b - a) • v - y b)
    have heq : y b + ((b - a) • v - y b) = (b - a) • v := by abel
    rw [heq, norm_sub_rev ((b - a) • v) (y b)] at h
    linarith
  rw [norm_smul, Real.norm_eq_abs] at htri
  linarith

/-! ### Expanding maps on `ℝ³` and Lebesgue measure pushforward bound -/

/-- Any map `φ : R3 → R3` expanding distances by at least `c > 0` (`c * ‖x - y‖ ≤ ‖φ x - φ y‖`)
satisfies `volume (φ ⁻¹' E) ≤ ENNReal.ofReal (c⁻¹ ^ 3) * volume E` for every set `E ⊆ R3`. -/
lemma volume_preimage_le_of_expanding {φ : R3 → R3} {c : ℝ} (hc : 0 < c)
    (hexp : ∀ x y : R3, c * ‖x - y‖ ≤ ‖φ x - φ y‖) (E : Set R3) :
    volume (φ ⁻¹' E) ≤ ENNReal.ofReal (c⁻¹ ^ 3) * volume E := by
  classical
  -- `φ` is injective, so it admits a `c⁻¹`-Lipschitz left inverse `ψ` on `Set.range φ`.
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h1 := hexp x y
    rw [hxy, sub_self, norm_zero] at h1
    have h2 : ‖x - y‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  let ψ : R3 → R3 := Function.invFun φ
  have hψ_left : ∀ x : R3, ψ (φ x) = x := Function.leftInverse_invFun hinj
  have hψ_lip : LipschitzOnWith (Real.toNNReal c⁻¹) ψ (Set.range φ) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun y₁ hy₁ y₂ hy₂ => ?_
    rcases hy₁ with ⟨x₁, rfl⟩
    rcases hy₂ with ⟨x₂, rfl⟩
    rw [hψ_left x₁, hψ_left x₂, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), dist_eq_norm, dist_eq_norm]
    have h1 := hexp x₁ x₂
    calc ‖x₁ - x₂‖ = c⁻¹ * (c * ‖x₁ - x₂‖) := by field_simp [ne_of_gt hc]
      _ ≤ c⁻¹ * ‖φ x₁ - φ x₂‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  have hsub : φ ⁻¹' E ⊆ ψ '' (E ∩ Set.range φ) := by
    intro x hx
    exact ⟨φ x, ⟨hx, ⟨x, rfl⟩⟩, hψ_left x⟩
  -- Compare `volume` and `μH[3]` on `R3` via Haar-measure uniqueness!
  have hfinrank : Module.finrank ℝ R3 = 3 := by
    simp [R3, finrank_euclideanSpace]
  have hH_le : (μH[(3 : ℝ)] : Measure R3) (φ ⁻¹' E) ≤
      ENNReal.ofReal (c⁻¹ ^ 3) * (μH[(3 : ℝ)] : Measure R3) E := by
    calc (μH[(3 : ℝ)] : Measure R3) (φ ⁻¹' E)
        ≤ (μH[(3 : ℝ)] : Measure R3) (ψ '' (E ∩ Set.range φ)) := measure_mono hsub
      _ ≤ ((Real.toNNReal c⁻¹ : ℝ≥0∞) ^ (3 : ℝ)) * (μH[(3 : ℝ)] : Measure R3) (E ∩ Set.range φ) :=
          (hψ_lip.mono Set.inter_subset_right).hausdorffMeasure_image_le (d := 3) (by norm_num)
      _ ≤ ENNReal.ofReal (c⁻¹ ^ 3) * (μH[(3 : ℝ)] : Measure R3) E := by
          have hpow : ((Real.toNNReal c⁻¹ : ℝ≥0∞) ^ (3 : ℝ)) = ENNReal.ofReal (c⁻¹ ^ 3) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
              ENNReal.ofReal_pow (inv_nonneg.mpr hc.le), ENNReal.ofReal]
          rw [hpow]
          gcongr
          exact Set.inter_subset_left
  -- Transfer from `μH[3]` to `volume` using `Measure.isAddLeftInvariant_eq_smul`.
  have : Measure.IsAddHaarMeasure (μH[(3 : ℝ)] : Measure R3) := by
    have h3 : (3 : ℝ) = ((Module.finrank ℝ R3 : ℕ) : ℝ) := by rw [hfinrank]; norm_num
    rw [h3]
    infer_instance
  have hvol_eq : (volume : Measure R3) =
      Measure.addHaarScalarFactor (volume : Measure R3) (μH[(3 : ℝ)] : Measure R3) •
        (μH[(3 : ℝ)] : Measure R3) :=
    Measure.isAddLeftInvariant_eq_smul (volume : Measure R3) (μH[(3 : ℝ)] : Measure R3)
  rw [hvol_eq]
  simp only [FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc _ ≤ (Measure.addHaarScalarFactor (volume : Measure R3) (μH[(3 : ℝ)] : Measure R3) : ℝ≥0∞) *
          (ENNReal.ofReal (c⁻¹ ^ 3) * (μH[(3 : ℝ)] : Measure R3) E) := by gcongr
    _ = ENNReal.ofReal (c⁻¹ ^ 3) *
          ((Measure.addHaarScalarFactor (volume : Measure R3) (μH[(3 : ℝ)] : Measure R3) : ℝ≥0∞) *
            (μH[(3 : ℝ)] : Measure R3) E) := by ring

/-- Measure-level pushforward bound for an expanding measurable map `φ : R3 → R3`:
`Measure.map φ volume ≤ ENNReal.ofReal (c⁻¹ ^ 3) • volume`, hence for any measurable
`h : R3 → ℝ≥0∞`, `∫⁻ v, h (φ v) ≤ ENNReal.ofReal (c⁻¹ ^ 3) * ∫⁻ y, h y`. -/
lemma lintegral_comp_le_of_expanding {φ : R3 → R3} {c : ℝ} (hc : 0 < c)
    (hφ_meas : Measurable φ) (hexp : ∀ x y : R3, c * ‖x - y‖ ≤ ‖φ x - φ y‖)
    {h : R3 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ v : R3, h (φ v) ≤ ENNReal.ofReal (c⁻¹ ^ 3) * ∫⁻ y : R3, h y := by
  have hmap_le : Measure.map φ (volume : Measure R3) ≤
      ENNReal.ofReal (c⁻¹ ^ 3) • (volume : Measure R3) :=
    Measure.le_iff.mpr fun E hE => by
      rw [Measure.map_apply hφ_meas hE, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact volume_preimage_le_of_expanding hc hexp E
  calc ∫⁻ v : R3, h (φ v)
      = ∫⁻ y : R3, h y ∂(Measure.map φ volume) := (lintegral_map hh hφ_meas).symm
    _ ≤ ∫⁻ y : R3, h y ∂(ENNReal.ofReal (c⁻¹ ^ 3) • (volume : Measure R3)) :=
        lintegral_mono' hmap_le le_rfl
    _ = ENNReal.ofReal (c⁻¹ ^ 3) * ∫⁻ y : R3, h y := lintegral_smul_measure _ _

/-! ### Extended background on `[-Tbar, T]` and the two-time joint density bound (`eq:twotime`) -/

/-- A Vlasov background extended by zero to `[-Tbar, 0)` satisfying \eqref{eq:fieldnorm},
together with its two-time characteristic flow `Ψ t t'`. -/
structure ExtendedBackground extends VlasovBackground where
  Tbar : ℝ
  hTbar : 0 < Tbar
  hTbar_le : Tbar ≤ T
  D0 : ℝ → ℝ
  hD0_nn : ∀ t, 0 ≤ D0 t
  hD0_zero : ∀ t < 0, D0 t = 0
  hD0_int : IntegrableOn D0 (Icc (0 : ℝ) T) volume
  hE_lip_D0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : R3, ‖E t x - E t y‖ ≤ D0 t * ‖x - y‖
  hfield : ∫ t in Icc (0 : ℝ) T, (t + Tbar) * D0 t ≤ 1 / 16
  /-- Two-time characteristic flow `Ψ t t' w` transporting phase point `w` from time `t` to `t'`. -/
  Ψ : ℝ → ℝ → PhasePoint → PhasePoint
  hΨ_meas : ∀ t t', Measurable (Ψ t t')
  hΨ0_joint_meas : Measurable (fun p : ℝ × PhasePoint => Ψ 0 p.1 p.2)
  hΨ_self : ∀ t w, Ψ t t w = w
  hΨ_zero : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, Ψ 0 t z = Φ t z
  hΨ_comp : ∀ t ∈ Icc (-Tbar) T, ∀ t' ∈ Icc (-Tbar) T, ∀ z,
    Ψ t t' (Ψ 0 t z) = Ψ 0 t' z
  hΨ_cont_pos : ∀ t ∈ Icc (-Tbar) T, ∀ w, ContinuousOn (fun s => (Ψ t s w).1) (Icc (-Tbar) T)
  hΨ_cont_vel : ∀ t ∈ Icc (-Tbar) T, ∀ w, ContinuousOn (fun s => (Ψ t s w).2) (Icc (-Tbar) T)
  hΨ_ode_pos : ∀ t ∈ Icc (-Tbar) T, ∀ s ∈ Icc (-Tbar) T, ∀ w,
    (Ψ t s w).1 - w.1 = ∫ u in t..s, (Ψ t u w).2
  hΨ_ode_vel : ∀ t ∈ Icc (-Tbar) T, ∀ s ∈ Icc (-Tbar) T, ∀ w,
    (Ψ t s w).2 - w.2 = ∫ u in t..s, (if u < 0 then (0 : R3) else E u (Ψ t u w).1)
  /-- Extended phase density `f_ext t` (equals `f t` on `[0, T]` and free-streamed `f 0` on `[-Tbar, 0)`). -/
  fExt : ℝ → PhasePoint → ℝ
  hfExt_meas : ∀ t, Measurable (fExt t)
  hfExt_nn : ∀ t ∈ Icc (-Tbar) T, ∀ w, 0 ≤ fExt t w
  hfExt_bound : ∀ t ∈ Icc (-Tbar) T, ∀ w, fExt t w ≤ Cf
  hfExt_support : ∀ t ∈ Icc (-Tbar) T, ∀ w, fExt t w ≠ 0 → ‖w.1‖ + ‖w.2‖ ≤ C0 + C0 + Emax
  hΨ_transport : ∀ t ∈ Icc (-Tbar) T,
    Measure.map (Ψ 0 t) (phaseDensity (f 0)) = phaseDensity (fExt t)

namespace ExtendedBackground

variable (B : ExtendedBackground)

/-- Extended field `E_ext t x = 0` for `t < 0` and `E t x` for `t ≥ 0`. -/
noncomputable def EExt (t : ℝ) (x : R3) : R3 :=
  if t < 0 then 0 else B.E t x

lemma norm_EExt_sub_le {t : ℝ} (ht : t ∈ Icc (-B.Tbar) B.T) (x y : R3) :
    ‖B.EExt t x - B.EExt t y‖ ≤ B.D0 t * ‖x - y‖ := by
  unfold EExt
  split_ifs with h
  · rw [sub_self, norm_zero, B.hD0_zero t h, zero_mul]
  · exact B.hE_lip_D0 t ⟨le_of_not_gt h, ht.2⟩ x y

lemma intervalIntegrable_EExt {t t' : ℝ} (ht : t ∈ Icc (-B.Tbar) B.T)
    (ht' : t' ∈ Icc (-B.Tbar) B.T) (w : PhasePoint) :
    IntervalIntegrable (fun s => B.EExt s (B.Ψ t s w).1) volume t t' := by
  have hsub : uIcc t t' ⊆ Icc (-B.Tbar) B.T := uIcc_subset_Icc ht ht'
  have hcont_pos : ContinuousOn (fun s => B.E s (B.Ψ t s w).1) (Icc (0 : ℝ) B.T) :=
    B.hE_cont.comp (continuousOn_id.prodMk ((B.hΨ_cont_pos t ht w).mono (Icc_subset_Icc (by linarith [B.hTbar]) le_rfl)))
      (fun s hs => ⟨hs, trivial⟩)
  have hint_pos : IntegrableOn (fun s => B.EExt s (B.Ψ t s w).1) (Icc (0 : ℝ) B.T) volume :=
    (hcont_pos.integrableOn_Icc).congr_fun (fun s hs => by simp [EExt, not_lt.mpr hs.1]) measurableSet_Icc
  have hint_neg : IntegrableOn (fun s => B.EExt s (B.Ψ t s w).1) (Ico (-B.Tbar) 0) volume :=
    (integrableOn_zero (s := Ico (-B.Tbar) 0) (μ := volume)).congr_fun
      (fun s hs => by simp [EExt, hs.2]) measurableSet_Ico
  have hsplit : Icc (-B.Tbar) B.T = Ico (-B.Tbar) 0 ∪ Icc (0 : ℝ) B.T := by
    ext s; simp only [mem_Icc, mem_union, mem_Ico]
    constructor
    · intro ⟨h1, h2⟩; by_cases hs : s < 0; exact Or.inl ⟨h1, hs⟩; exact Or.inr ⟨le_of_not_gt hs, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, h2.le.trans (B.hTbar.le.trans B.hTbar_le)⟩; exact ⟨by linarith [B.hTbar], h2⟩
  have hint_all : IntegrableOn (fun s => B.EExt s (B.Ψ t s w).1) (Icc (-B.Tbar) B.T) volume := by
    rw [hsplit]; exact hint_neg.union hint_pos
  exact (hint_all.mono_set hsub).intervalIntegrable

/-- Velocity-to-position expansion at two distinct times `t, t' ∈ [-Tbar, T]`:
`(14 / 15) * |t' - t| * ‖v₁ - v₂‖ ≤ ‖(Ψ t t' (x, v₁)).1 - (Ψ t t' (x, v₂)).1‖`. -/
lemma flow_vel_expanding {t t' : ℝ} (ht : t ∈ Icc (-B.Tbar) B.T) (ht' : t' ∈ Icc (-B.Tbar) B.T)
    (x v₁ v₂ : R3) :
    (14 / 15 : ℝ) * |t' - t| * ‖v₁ - v₂‖ ≤
      ‖(B.Ψ t t' (x, v₁)).1 - (B.Ψ t t' (x, v₂)).1‖ := by
  have hsub : uIcc t t' ⊆ Icc (-B.Tbar) B.T := uIcc_subset_Icc ht ht'
  let y : ℝ → R3 := fun s => (B.Ψ t s (x, v₁)).1 - (B.Ψ t s (x, v₂)).1
  let y' : ℝ → R3 := fun s => (B.Ψ t s (x, v₁)).2 - (B.Ψ t s (x, v₂)).2
  let y'' : ℝ → R3 := fun s => B.EExt s (B.Ψ t s (x, v₁)).1 - B.EExt s (B.Ψ t s (x, v₂)).1
  have hy_cont : ContinuousOn y (uIcc t t') :=
    ((B.hΨ_cont_pos t ht (x, v₁)).sub (B.hΨ_cont_pos t ht (x, v₂))).mono hsub
  have hy'_cont : ContinuousOn y' (uIcc t t') :=
    ((B.hΨ_cont_vel t ht (x, v₁)).sub (B.hΨ_cont_vel t ht (x, v₂))).mono hsub
  have hy''_int : IntervalIntegrable y'' volume t t' :=
    (B.intervalIntegrable_EExt ht ht' (x, v₁)).sub (B.intervalIntegrable_EExt ht ht' (x, v₂))
  have hya : y t = 0 := by
    dsimp only [y]; rw [B.hΨ_self t (x, v₁), B.hΨ_self t (x, v₂), sub_self]
  have hy'a : y' t = v₁ - v₂ := by
    dsimp only [y']; rw [B.hΨ_self t (x, v₁), B.hΨ_self t (x, v₂)]
  have hy_ode : ∀ s ∈ uIcc t t', y s - y t = ∫ u in t..s, y' u := by
    intro s hs
    have h1 := B.hΨ_ode_pos t ht s (hsub hs) (x, v₁)
    have h2 := B.hΨ_ode_pos t ht s (hsub hs) (x, v₂)
    have hint1 : IntervalIntegrable (fun u => (B.Ψ t u (x, v₁)).2) volume t s :=
      ((B.hΨ_cont_vel t ht (x, v₁)).mono ((uIcc_subset_uIcc left_mem_uIcc hs).trans hsub)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun u => (B.Ψ t u (x, v₂)).2) volume t s :=
      ((B.hΨ_cont_vel t ht (x, v₂)).mono ((uIcc_subset_uIcc left_mem_uIcc hs).trans hsub)).intervalIntegrable
    dsimp only [y, y']
    rw [intervalIntegral.integral_sub hint1 hint2, ← h1, ← h2, B.hΨ_self t (x, v₁), B.hΨ_self t (x, v₂)]
    exact sub_sub_sub_comm _ _ _ _
  have hy'_ode : ∀ s ∈ uIcc t t', y' s - y' t = ∫ u in t..s, y'' u := by
    intro s hs
    have h1 : (B.Ψ t s (x, v₁)).2 - v₁ = ∫ u in t..s, B.EExt u (B.Ψ t u (x, v₁)).1 := by
      simpa only [EExt] using B.hΨ_ode_vel t ht s (hsub hs) (x, v₁)
    have h2 : (B.Ψ t s (x, v₂)).2 - v₂ = ∫ u in t..s, B.EExt u (B.Ψ t u (x, v₂)).1 := by
      simpa only [EExt] using B.hΨ_ode_vel t ht s (hsub hs) (x, v₂)
    have hsub_ts : uIcc t s ⊆ uIcc t t' := uIcc_subset_uIcc left_mem_uIcc hs
    have hi1 := (B.intervalIntegrable_EExt ht ht' (x, v₁)).mono_set hsub_ts
    have hi2 := (B.intervalIntegrable_EExt ht ht' (x, v₂)).mono_set hsub_ts
    dsimp only [y', y'']
    rw [intervalIntegral.integral_sub hi1 hi2, ← h1, ← h2, B.hΨ_self t (x, v₁), B.hΨ_self t (x, v₂)]
    exact sub_sub_sub_comm _ _ _ _
  have hbound : ∀ s ∈ uIcc t t', ‖y'' s‖ ≤ B.D0 s * ‖y s‖ :=
    fun s hs => B.norm_EExt_sub_le (hsub hs) (B.Ψ t s (x, v₁)).1 (B.Ψ t s (x, v₂)).1
  exact lemma_2_1_lower_sep (y := y) (y' := y') (y'' := y'') (v := v₁ - v₂)
    B.hTbar B.hTbar_le B.hT_le_one B.hD0_nn B.hD0_zero B.hD0_int B.hfield
    ht ht' hy_cont hy'_cont hy''_int hya hy'a hy_ode hy'_ode hbound

/-- **Lemma `l:separation` (Part 2, `eq:twotime`)**: for any `t ≠ t'` in `[-Tbar, T]` and any
measurable `g : R3 × R3 → ℝ≥0∞`, the two-time expectation against `phaseDensity (B.f 0)` is
bounded by `C * |t - t'|⁻³ * ∫⁻ x, ∫⁻ y, g (x, y)` with `C = B.Cf * (15 / 14)^3`. -/
theorem two_time_lintegral_le {t t' : ℝ}
    (ht : t ∈ Icc (-B.Tbar) B.T) (ht' : t' ∈ Icc (-B.Tbar) B.T) (hne : t ≠ t')
    {g : R3 × R3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : PhasePoint, g ((B.Ψ 0 t z).1, (B.Ψ 0 t' z).1) ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * (|t - t'| ^ 3)⁻¹) *
        ∫⁻ x : R3, ∫⁻ y : R3, g (x, y) := by
  have hd_pos : 0 < |t' - t| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hc_pos : 0 < (14 / 15 : ℝ) * |t' - t| := by positivity
  have hcomp_eq : ∀ z : PhasePoint, g ((B.Ψ 0 t z).1, (B.Ψ 0 t' z).1) =
      (fun w : PhasePoint => g (w.1, (B.Ψ t t' w).1)) (B.Ψ 0 t z) := by
    intro z; simp only [B.hΨ_comp t ht t' ht' z]
  have hg_w : Measurable (fun w : PhasePoint => g (w.1, (B.Ψ t t' w).1)) :=
    hg.comp (measurable_fst.prodMk (measurable_fst.comp (B.hΨ_meas t t')))
  simp_rw [hcomp_eq]
  rw [← lintegral_map hg_w (B.hΨ_meas 0 t), B.hΨ_transport t ht]
  unfold phaseDensity
  rw [lintegral_withDensity_eq_lintegral_mul _ (B.hfExt_meas t).ennreal_ofReal hg_w]
  have hCf_le : ∫⁻ w : PhasePoint, ENNReal.ofReal (B.fExt t w) * g (w.1, (B.Ψ t t' w).1) ≤
      ENNReal.ofReal B.Cf * ∫⁻ w : PhasePoint, g (w.1, (B.Ψ t t' w).1) := by
    rw [← lintegral_const_mul _ hg_w]
    exact lintegral_mono fun w => by gcongr; exact B.hfExt_bound t ht w
  refine hCf_le.trans ?_
  rw [Measure.volume_eq_prod, lintegral_prod _ hg_w.aemeasurable]
  have hinner : ∀ x : R3, ∫⁻ v : R3, g (x, (B.Ψ t t' (x, v)).1) ≤
      ENNReal.ofReal (((14 / 15 : ℝ) * |t' - t|)⁻¹ ^ 3) * ∫⁻ y : R3, g (x, y) := by
    intro x
    let φ : R3 → R3 := fun v => (B.Ψ t t' (x, v)).1
    have hφ_meas : Measurable φ :=
      measurable_fst.comp ((B.hΨ_meas t t').comp (measurable_const.prodMk measurable_id))
    have hh_meas : Measurable (fun y : R3 => g (x, y)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    exact lintegral_comp_le_of_expanding hc_pos hφ_meas (fun v₁ v₂ => B.flow_vel_expanding ht ht' x v₁ v₂) hh_meas
  calc ENNReal.ofReal B.Cf * ∫⁻ x : R3, ∫⁻ v : R3, g (x, (B.Ψ t t' (x, v)).1)
      ≤ ENNReal.ofReal B.Cf * ∫⁻ x : R3,
          (ENNReal.ofReal (((14 / 15 : ℝ) * |t' - t|)⁻¹ ^ 3) * ∫⁻ y : R3, g (x, y)) := by
        gcongr with x; exact hinner x
    _ = ENNReal.ofReal B.Cf * ENNReal.ofReal (((14 / 15 : ℝ) * |t' - t|)⁻¹ ^ 3) *
          ∫⁻ x : R3, ∫⁻ y : R3, g (x, y) := by
        rw [lintegral_const_mul _ (hg.lintegral_prod_right'), mul_assoc]
    _ = ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * (|t - t'| ^ 3)⁻¹) *
          ∫⁻ x : R3, ∫⁻ y : R3, g (x, y) := by
        congr 1
        rw [← ENNReal.ofReal_mul B.hCf.le]
        congr 1
        rw [abs_sub_comm t t']
        field_simp [ne_of_gt hd_pos]

end ExtendedBackground

/-! ### Part 2: Test functionals `W_{p,q}` and `B_λ`, and Lemma `l:two` -/

/-- Integrand `H_t` of `\cW_{p,q}(X, Z)` (`eq:Wtest`) valued in `ℝ≥0∞`. -/
noncomputable def WIntegrand (C3 p q : ℝ) (Xpos Xvel Zpos Zvel : ℝ → R3) (t : ℝ) : ℝ≥0∞ :=
  if ‖Xpos t - Zpos t‖ ≤ C3 * p ∧ ‖Xvel t - Zvel t‖ ≤ C3 * q then
    ENNReal.ofReal ((p ^ 3 * q)⁻¹)
  else 0

/-- Encounter test functional `\cW_{p,q}(X, Z)` (`eq:Wtest`) on a time set `J`. -/
noncomputable def WTest (J : Set ℝ) (C3 p q : ℝ) (Xpos Xvel Zpos Zvel : ℝ → R3) : ℝ≥0∞ :=
  ∫⁻ t in J, WIntegrand C3 p q Xpos Xvel Zpos Zvel t

/-- Integrand `(λ + ‖X(t) - Z(t)‖)⁻²` of `\cB_λ(X, Z)` (`eq:Btest`) valued in `ℝ≥0∞`. -/
noncomputable def BIntegrand (lam : ℝ) (Xpos Zpos : ℝ → R3) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((lam + ‖Xpos t - Zpos t‖) ^ 2)⁻¹)

/-- Smoothed proximity kernel `\cB_λ(X, Z)` (`eq:Btest`) on a time set `J`. -/
noncomputable def BTest (J : Set ℝ) (b lam : ℝ) (Xpos Zpos : ℝ → R3) : ℝ≥0∞ :=
  ENNReal.ofReal (lam / b) * ∫⁻ t in J, BIntegrand lam Xpos Zpos t

lemma WIntegrand_comm (C3 p q : ℝ) (Xpos Xvel Zpos Zvel : ℝ → R3) (t : ℝ) :
    WIntegrand C3 p q Xpos Xvel Zpos Zvel t = WIntegrand C3 p q Zpos Zvel Xpos Xvel t := by
  unfold WIntegrand
  rw [norm_sub_rev (Xpos t) (Zpos t), norm_sub_rev (Xvel t) (Zvel t)]

lemma WTest_comm (J : Set ℝ) (C3 p q : ℝ) (Xpos Xvel Zpos Zvel : ℝ → R3) :
    WTest J C3 p q Xpos Xvel Zpos Zvel = WTest J C3 p q Zpos Zvel Xpos Xvel := by
  unfold WTest
  congr 1; ext t; exact WIntegrand_comm C3 p q Xpos Xvel Zpos Zvel t

lemma BIntegrand_comm (lam : ℝ) (Xpos Zpos : ℝ → R3) (t : ℝ) :
    BIntegrand lam Xpos Zpos t = BIntegrand lam Zpos Xpos t := by
  unfold BIntegrand
  rw [norm_sub_rev (Xpos t) (Zpos t)]

lemma BTest_comm (J : Set ℝ) (b lam : ℝ) (Xpos Zpos : ℝ → R3) :
    BTest J b lam Xpos Zpos = BTest J b lam Zpos Xpos := by
  unfold BTest
  congr 2; ext t; exact BIntegrand_comm lam Xpos Zpos t

/-! #### Elementary 3D and 1D integral bounds -/

private lemma unitBallVolumeR3_pos : 0 < unitBallVolumeR3 :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : R3) zero_lt_one).ne'
    measure_ball_lt_top.ne

private lemma volume_closedBall_R3 (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (unitBallVolumeR3 * r ^ 3) := by
  rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have h := volume_real_closedBall_R3 x hr
  rw [measureReal_def] at h
  rw [h, mul_comm]

private lemma sFinite_phaseDensity (g : PhasePoint → ℝ) : SFinite (phaseDensity g) := by
  unfold phaseDensity; infer_instance

/-- 3D dyadic integral bound: `∫_{ℝ³} (λ + ‖x - z₀‖)⁻⁴ dx ≤ 17 * unitBallVolumeR3 / λ`. -/
lemma lintegral_inv_add_norm_pow_four_le {lam : ℝ} (hlam : 0 < lam) (z0 : R3) :
    ∫⁻ x : R3, ENNReal.ofReal (((lam + ‖x - z0‖) ^ 4)⁻¹) ≤
      ENNReal.ofReal (17 * unitBallVolumeR3 / lam) := by
  -- Translate `x ↦ x + z0` to reduce to `z0 = 0`.
  have hshift :
      ∫⁻ x : R3, ENNReal.ofReal (((lam + ‖x - z0‖) ^ 4)⁻¹) =
        ∫⁻ x : R3, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹) :=
    lintegral_sub_right_eq_self (fun x : R3 => ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹)) z0
  rw [hshift]
  -- Cover `ℝ³` by `B₀ = closedBall 0 lam` and annuli `A_k = {x | 2^k * lam < ‖x‖ ≤ 2^(k+1) * lam}`.
  let B0 : Set R3 := Metric.closedBall 0 lam
  let A : ℕ → Set R3 := fun k => {x : R3 | (2 : ℝ) ^ k * lam < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (k + 1) * lam}
  have hcov : (univ : Set R3) ⊆ B0 ∪ ⋃ k : ℕ, A k := by
    intro x _
    by_cases hx : ‖x‖ ≤ lam
    · exact Or.inl (by simpa [B0, Metric.mem_closedBall, dist_zero_right] using hx)
    · right
      push Not at hx
      -- Find `k : ℕ` with `2^k * lam < ‖x‖ ≤ 2^(k+1) * lam`.
      have hratio : 1 < ‖x‖ / lam := (one_lt_div hlam).mpr hx
      obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ / lam)
      have hpow : ∃ k : ℕ, ‖x‖ ≤ (2 : ℝ) ^ (k + 1) * lam := by
        refine ⟨N, ?_⟩
        have h1 : (N : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
          have := Nat.lt_two_pow_self (n := N + 1)
          have h2 : (N : ℝ) < ((2 ^ (N + 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_succ_self N).trans this
          simpa using h2.le
        have h2 : ‖x‖ / lam ≤ (2 : ℝ) ^ (N + 1) := hN.le.trans h1
        exact (div_le_iff₀ hlam).mp h2
      classical
      let k := Nat.find hpow
      have hk : ‖x‖ ≤ (2 : ℝ) ^ (k + 1) * lam := Nat.find_spec hpow
      have hk_gt : (2 : ℝ) ^ k * lam < ‖x‖ := by
        cases hk_eq : Nat.find hpow with
        | zero => simpa [k, hk_eq] using hx
        | succ m =>
          have hmin := Nat.find_min hpow (by omega : m < Nat.find hpow)
          push Not at hmin
          simpa [k, hk_eq] using hmin
      exact mem_iUnion.mpr ⟨k, hk_gt, hk⟩
  have hle_sum :
      ∫⁻ x : R3, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹) ≤
        (∫⁻ x in B0, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹)) +
          ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹) := by
    calc ∫⁻ x : R3, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹)
        = ∫⁻ x in (univ : Set R3), ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹) := by simp
      _ ≤ ∫⁻ x in (B0 ∪ ⋃ k : ℕ, A k), ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹) :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ x in B0, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹)) +
            ∫⁻ x in (⋃ k : ℕ, A k), ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹) :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ x in B0, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹)) +
            ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹) := by
          gcongr; exact lintegral_iUnion_le _ _
  have hB0 :
      ∫⁻ x in B0, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹) ≤
        ENNReal.ofReal (unitBallVolumeR3 / lam) := by
    calc ∫⁻ x in B0, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹)
        ≤ ∫⁻ _ in B0, ENNReal.ofReal ((lam ^ 4)⁻¹) := by
          refine setLIntegral_mono' measurableSet_closedBall fun x _ => ?_
          apply ENNReal.ofReal_le_ofReal
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hlam.le (by linarith [norm_nonneg x]) 4)
      _ = ENNReal.ofReal ((lam ^ 4)⁻¹) * volume B0 := by simp
      _ = ENNReal.ofReal ((lam ^ 4)⁻¹) * ENNReal.ofReal (unitBallVolumeR3 * lam ^ 3) := by
          rw [volume_closedBall_R3 0 hlam.le]
      _ = ENNReal.ofReal (unitBallVolumeR3 / lam) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [ne_of_gt hlam]
  have hAk : ∀ k : ℕ,
      ∫⁻ x in A k, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹) ≤
        ENNReal.ofReal (8 * unitBallVolumeR3 / lam) * ((2 : ℝ≥0∞)⁻¹) ^ k := by
    intro k
    have hA_sub : A k ⊆ Metric.closedBall 0 ((2 : ℝ) ^ (k + 1) * lam) := by
      intro x hx; simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hA_meas : MeasurableSet (A k) :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k * lam := by positivity
    calc ∫⁻ x in A k, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹)
        ≤ ∫⁻ _ in A k, ENNReal.ofReal ((((2 : ℝ) ^ k * lam) ^ 4)⁻¹) := by
          refine setLIntegral_mono' hA_meas fun x hx => ?_
          apply ENNReal.ofReal_le_ofReal
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpow_pos.le (by linarith [hx.1]) 4)
      _ = ENNReal.ofReal ((((2 : ℝ) ^ k * lam) ^ 4)⁻¹) * volume (A k) := by simp
      _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ k * lam) ^ 4)⁻¹) *
            volume (Metric.closedBall (0 : R3) ((2 : ℝ) ^ (k + 1) * lam)) :=
          mul_le_mul_of_nonneg_left (measure_mono hA_sub) zero_le
      _ = ENNReal.ofReal ((((2 : ℝ) ^ k * lam) ^ 4)⁻¹) *
            ENNReal.ofReal (unitBallVolumeR3 * ((2 : ℝ) ^ (k + 1) * lam) ^ 3) := by
          rw [volume_closedBall_R3 0 (by positivity)]
      _ = ENNReal.ofReal ((8 * unitBallVolumeR3 / lam) * ((2 : ℝ)⁻¹) ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
          rw [pow_succ, inv_pow]
          field_simp [ne_of_gt hlam, h2k]
          ring
      _ = ENNReal.ofReal (8 * unitBallVolumeR3 / lam) * ((2 : ℝ≥0∞)⁻¹) ^ k := by
          rw [ENNReal.ofReal_mul (by have := unitBallVolumeR3_pos; positivity),
            ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
          simp
  have hsum_le :
      ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹) ≤
        ENNReal.ofReal (16 * unitBallVolumeR3 / lam) := by
    calc ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (((lam + ‖x‖) ^ 4)⁻¹)
        ≤ ∑' k : ℕ, ENNReal.ofReal (8 * unitBallVolumeR3 / lam) * ((2 : ℝ≥0∞)⁻¹) ^ k :=
          tsum_le_tsum hAk
      _ = ENNReal.ofReal (8 * unitBallVolumeR3 / lam) * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (8 * unitBallVolumeR3 / lam) * 2 := by
          rw [ENNReal.tsum_geometric]
          congr 1
          have : (1 - (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.sub_eq_of_eq_add (by simp)]
            rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
          rw [this, inv_inv]
      _ = ENNReal.ofReal (16 * unitBallVolumeR3 / lam) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by have := unitBallVolumeR3_pos; positivity)]
          congr 1; ring
  refine hle_sum.trans ((add_le_add hB0 hsum_le).trans ?_)
  rw [← ENNReal.ofReal_add (by have := unitBallVolumeR3_pos; positivity)
    (by have := unitBallVolumeR3_pos; positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith [show unitBallVolumeR3 / lam + 16 * unitBallVolumeR3 / lam = 17 * unitBallVolumeR3 / lam by ring]

/-- 1D integral bound: `∫_{-∞}^∞ (c + |t - t'|)⁻³ dt' ≤ c⁻²` for `c > 0`. -/
lemma lintegral_inv_add_abs_pow_three_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ∫⁻ t' : ℝ, ENNReal.ofReal (((c + |t - t'|) ^ 3)⁻¹) ≤ ENNReal.ofReal ((c ^ 2)⁻¹) := by
  have hIci : ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (((c + u) ^ 3)⁻¹) ≤
      ENNReal.ofReal ((2 * c ^ 2)⁻¹) := by
    have hcov : Ici (0 : ℝ) = ⋃ n : ℕ, Icc (0 : ℝ) (n : ℝ) := by
      ext u; simp only [mem_Ici, mem_iUnion, mem_Icc]
      constructor
      · intro hu; obtain ⟨n, hn⟩ := exists_nat_ge u; exact ⟨n, hu, hn⟩
      · rintro ⟨_, hu, _⟩; exact hu
    have hmono : Monotone (fun n : ℕ => Icc (0 : ℝ) (n : ℝ)) :=
      fun m n hmn => Icc_subset_Icc_right (by exact_mod_cast hmn)
    have hsup : ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (((c + u) ^ 3)⁻¹) =
        ⨆ n : ℕ, ∫⁻ u in Icc (0 : ℝ) (n : ℝ), ENNReal.ofReal (((c + u) ^ 3)⁻¹) := by
      have h1 : ∀ u, (Ici (0 : ℝ)).indicator (fun u => ENNReal.ofReal (((c + u) ^ 3)⁻¹)) u =
          ⨆ n : ℕ, (Icc (0 : ℝ) (n : ℝ)).indicator (fun u => ENNReal.ofReal (((c + u) ^ 3)⁻¹)) u := by
        intro u; rw [hcov, Set.indicator_iUnion_apply]; simp
      have hmono_fn : Monotone (fun n : ℕ =>
          (Icc (0 : ℝ) (n : ℝ)).indicator (fun u => ENNReal.ofReal (((c + u) ^ 3)⁻¹))) :=
        fun m n hmn u => Set.indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le) u
      have hf_m : Measurable (fun u : ℝ => ENNReal.ofReal (((c + u) ^ 3)⁻¹)) :=
        ENNReal.measurable_ofReal.comp (((measurable_const.add measurable_id).pow_const 3).inv)
      rw [← lintegral_indicator measurableSet_Ici]
      simp_rw [h1]
      rw [lintegral_iSup (fun n => hf_m.indicator measurableSet_Icc) hmono_fn]
      congr 1; ext n; exact lintegral_indicator measurableSet_Icc _
    rw [hsup]
    refine iSup_le fun n => ?_
    have hcont : ContinuousOn (fun u : ℝ => ((c + u) ^ 3)⁻¹) (Icc (0 : ℝ) (n : ℝ)) := by
      refine ContinuousOn.inv₀ ((continuousOn_const.add continuousOn_id).pow 3) fun u hu => ?_
      have hcu : 0 < c + u := by linarith [hu.1]
      exact pow_ne_zero 3 hcu.ne'
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) (n : ℝ),
        HasDerivAt (fun x : ℝ => -((2 * (c + x) ^ 2)⁻¹)) (((c + u) ^ 3)⁻¹) u := by
      intro u hu
      have hu0 : 0 ≤ u := by rw [uIcc_of_le (Nat.cast_nonneg n)] at hu; exact hu.1
      have hcu : 0 < c + u := by linarith
      have h1 : HasDerivAt (fun x : ℝ => 2 * (c + x) ^ 2) (4 * (c + u)) u := by
        have hsq : HasDerivAt (fun x : ℝ => (c + x) ^ 2) (2 * (c + u) ^ 1 * 1) u :=
          ((hasDerivAt_id u).const_add c).pow 2
        convert hsq.const_mul 2 using 1; ring
      have h2 := (h1.inv (by positivity)).neg
      convert h2 using 1
      field_simp [ne_of_gt hcu]; ring
    have hint : ∫ u in (0 : ℝ)..(n : ℝ), ((c + u) ^ 3)⁻¹ =
        (2 * c ^ 2)⁻¹ - (2 * (c + (n : ℝ)) ^ 2)⁻¹ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg n)]
            exact hcont.integrableOn_Icc)]
      simp; ring
    have hnn : ∀ u ∈ Icc (0 : ℝ) (n : ℝ), 0 ≤ ((c + u) ^ 3)⁻¹ := fun u hu => by
      have hcu : 0 < c + u := by linarith [hu.1]
      exact inv_nonneg.mpr (pow_nonneg hcu.le 3)
    have heq : ∫⁻ u in Icc (0 : ℝ) (n : ℝ), ENNReal.ofReal (((c + u) ^ 3)⁻¹) =
        ENNReal.ofReal (∫ u in Icc (0 : ℝ) (n : ℝ), ((c + u) ^ 3)⁻¹) :=
      (ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc hnn)).symm
    rw [heq, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (Nat.cast_nonneg n), hint]
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ (2 * (c + (n : ℝ)) ^ 2)⁻¹ := by positivity
    linarith
  have hshift :
      ∫⁻ t' : ℝ, ENNReal.ofReal (((c + |t - t'|) ^ 3)⁻¹) =
        ∫⁻ u : ℝ, ENNReal.ofReal (((c + |u|) ^ 3)⁻¹) := by
    have h1 : ∀ t' : ℝ, |t - t'| = |t' - t| := fun t' => abs_sub_comm t t'
    simp_rw [h1]
    exact lintegral_sub_right_eq_self (fun u : ℝ => ENNReal.ofReal (((c + |u|) ^ 3)⁻¹)) t
  rw [hshift]
  have hsplit : (univ : Set ℝ) = Ici (0 : ℝ) ∪ Iic (0 : ℝ) := by
    ext u; simp
  have hIic : ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal (((c + |u|) ^ 3)⁻¹) =
      ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (((c + u) ^ 3)⁻¹) := by
    have h1 : ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal (((c + |u|) ^ 3)⁻¹) =
        ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal (((c + (-u)) ^ 3)⁻¹) :=
      setLIntegral_congr_fun measurableSet_Iic fun u hu => by rw [abs_of_nonpos (mem_Iic.mp hu)]
    rw [h1, ← lintegral_indicator measurableSet_Iic, ← lintegral_neg_eq_self,
      ← lintegral_indicator measurableSet_Ici]
    congr 1; ext u
    by_cases hu : 0 ≤ u
    · have h1' : -u ∈ Iic (0 : ℝ) := by simp [hu]
      have h2' : u ∈ Ici (0 : ℝ) := hu
      simp [Set.indicator_of_mem h1', Set.indicator_of_mem h2']
    · have h1' : -u ∉ Iic (0 : ℝ) := by simp [hu]
      have h2' : u ∉ Ici (0 : ℝ) := hu
      simp [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2']
  have hIci' : ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (((c + |u|) ^ 3)⁻¹) =
      ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (((c + u) ^ 3)⁻¹) :=
    setLIntegral_congr_fun measurableSet_Ici fun u hu => by rw [abs_of_nonneg (mem_Ici.mp hu)]
  calc ∫⁻ u : ℝ, ENNReal.ofReal (((c + |u|) ^ 3)⁻¹)
      = ∫⁻ u in (Ici (0 : ℝ) ∪ Iic (0 : ℝ)), ENNReal.ofReal (((c + |u|) ^ 3)⁻¹) := by
        rw [← hsplit]; simp
    _ ≤ (∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (((c + |u|) ^ 3)⁻¹)) +
          (∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal (((c + |u|) ^ 3)⁻¹)) :=
        lintegral_union_le _ _ _
    _ = (∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (((c + u) ^ 3)⁻¹)) +
          (∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (((c + u) ^ 3)⁻¹)) := by
        rw [hIci', hIic]
    _ ≤ ENNReal.ofReal ((2 * c ^ 2)⁻¹) + ENNReal.ofReal ((2 * c ^ 2)⁻¹) :=
        add_le_add hIci hIci
    _ = ENNReal.ofReal ((c ^ 2)⁻¹) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp [ne_of_gt hc]; ring

/-- 1D integral bound for `(eq:WB2)`: splitting at `d = lam / q` gives `≤ 6 / lam`. -/
lemma lintegral_min_WB2_le {lam q : ℝ} (hlam : 0 < lam) (hq : 0 < q) (t : ℝ) :
    ∫⁻ t' : ℝ, ENNReal.ofReal (min (q / lam ^ 2)
        ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) ≤
      ENNReal.ofReal (6 / lam) := by
  let g : ℝ → ℝ := fun u => min (q / lam ^ 2) ((Real.sqrt (q * lam) * (u * Real.sqrt u))⁻¹)
  have hshift :
      ∫⁻ t' : ℝ, ENNReal.ofReal (g |t - t'|) = ∫⁻ u : ℝ, ENNReal.ofReal (g |u|) := by
    have h1 : ∀ t' : ℝ, |t - t'| = |t' - t| := fun t' => abs_sub_comm t t'
    simp_rw [h1]
    exact lintegral_sub_right_eq_self (fun u : ℝ => ENNReal.ofReal (g |u|)) t
  change ∫⁻ t' : ℝ, ENNReal.ofReal (g |t - t'|) ≤ _
  rw [hshift]
  have hIci : ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (g u) ≤ ENNReal.ofReal (3 / lam) := by
    let u0 : ℝ := lam / q
    have hu0 : 0 < u0 := by positivity
    have hsplit_Ici : Ici (0 : ℝ) ⊆ Icc (0 : ℝ) u0 ∪ Ici u0 := by
      intro u hu
      by_cases h : u ≤ u0; exact Or.inl ⟨hu, h⟩; exact Or.inr (le_of_not_ge h)
    have hpart1 : ∫⁻ u in Icc (0 : ℝ) u0, ENNReal.ofReal (g u) ≤ ENNReal.ofReal (1 / lam) := by
      calc ∫⁻ u in Icc (0 : ℝ) u0, ENNReal.ofReal (g u)
          ≤ ∫⁻ _ in Icc (0 : ℝ) u0, ENNReal.ofReal (q / lam ^ 2) := by
            refine setLIntegral_mono' measurableSet_Icc fun u _ =>
              ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ = ENNReal.ofReal (q / lam ^ 2) * volume (Icc (0 : ℝ) u0) := by simp
        _ = ENNReal.ofReal (q / lam ^ 2) * ENNReal.ofReal u0 := by
            rw [Real.volume_Icc, sub_zero]
        _ = ENNReal.ofReal (1 / lam) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [u0]; field_simp [ne_of_gt hlam, ne_of_gt hq]
    have hpart2 : ∫⁻ u in Ici u0, ENNReal.ofReal (g u) ≤ ENNReal.ofReal (2 / lam) := by
      have hcov : Ici u0 = ⋃ n : ℕ, Icc u0 (u0 + (n : ℝ)) := by
        ext u; simp only [mem_Ici, mem_iUnion, mem_Icc]
        constructor
        · intro hu; obtain ⟨n, hn⟩ := exists_nat_ge (u - u0); exact ⟨n, hu, by linarith⟩
        · rintro ⟨_, hu, _⟩; exact hu
      have hmono : Monotone (fun n : ℕ => Icc u0 (u0 + (n : ℝ))) :=
        fun m n hmn => Icc_subset_Icc_right (by linarith [show (m : ℝ) ≤ n from by exact_mod_cast hmn])
      have hsup : ∫⁻ u in Ici u0, ENNReal.ofReal (g u) =
          ⨆ n : ℕ, ∫⁻ u in Icc u0 (u0 + (n : ℝ)), ENNReal.ofReal (g u) := by
        have h1 : ∀ u, (Ici u0).indicator (fun u => ENNReal.ofReal (g u)) u =
            ⨆ n : ℕ, (Icc u0 (u0 + (n : ℝ))).indicator (fun u => ENNReal.ofReal (g u)) u := by
          intro u; rw [hcov, Set.indicator_iUnion_apply]; simp
        have hmono_fn : Monotone (fun n : ℕ =>
            (Icc u0 (u0 + (n : ℝ))).indicator (fun u => ENNReal.ofReal (g u))) :=
          fun m n hmn u => Set.indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le) u
        have hg_m : Measurable (fun u : ℝ => ENNReal.ofReal (g u)) :=
          ENNReal.measurable_ofReal.comp
            (measurable_const.min
              ((measurable_const.mul (measurable_id.mul Real.continuous_sqrt.measurable)).inv))
        rw [← lintegral_indicator measurableSet_Ici]
        simp_rw [h1]
        rw [lintegral_iSup (fun n => hg_m.indicator measurableSet_Icc) hmono_fn]
        congr 1; ext n; exact lintegral_indicator measurableSet_Icc _
      rw [hsup]
      refine iSup_le fun n => ?_
      have hle_tail :
          ∫⁻ u in Icc u0 (u0 + (n : ℝ)), ENNReal.ofReal (g u) ≤
            ∫⁻ u in Icc u0 (u0 + (n : ℝ)),
              ENNReal.ofReal ((Real.sqrt (q * lam) * (u * Real.sqrt u))⁻¹) :=
        setLIntegral_mono' measurableSet_Icc fun u _ =>
          ENNReal.ofReal_le_ofReal (min_le_right _ _)
      refine hle_tail.trans ?_
      have hcont : ContinuousOn (fun u : ℝ => (Real.sqrt (q * lam) * (u * Real.sqrt u))⁻¹)
          (Icc u0 (u0 + (n : ℝ))) := by
        refine ContinuousOn.inv₀
          (continuousOn_const.mul (continuousOn_id.mul Real.continuous_sqrt.continuousOn))
          fun u hu => ?_
        have hu_pos : 0 < u := lt_of_lt_of_le hu0 hu.1
        have hql_pos : 0 < Real.sqrt (q * lam) := Real.sqrt_pos.mpr (by positivity)
        have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
        exact mul_ne_zero hql_pos.ne' (mul_ne_zero hu_pos.ne' hsu_pos.ne')
      have hderiv : ∀ u ∈ uIcc u0 (u0 + (n : ℝ)),
          HasDerivAt (fun x : ℝ => -((2 : ℝ) / (Real.sqrt (q * lam) * Real.sqrt x)))
            ((Real.sqrt (q * lam) * (u * Real.sqrt u))⁻¹) u := by
        intro u hu
        have hu_pos : 0 < u := by
          rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])] at hu
          exact lt_of_lt_of_le hu0 hu.1
        have hql_pos : 0 < Real.sqrt (q * lam) := Real.sqrt_pos.mpr (by positivity)
        have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
        have hsq : HasDerivAt (fun x : ℝ => Real.sqrt x) (1 / (2 * Real.sqrt u)) u :=
          Real.hasDerivAt_sqrt hu_pos.ne'
        have hden : HasDerivAt (fun x : ℝ => Real.sqrt (q * lam) * Real.sqrt x)
            (Real.sqrt (q * lam) * (1 / (2 * Real.sqrt u))) u := hsq.const_mul _
        have hinv := (hden.inv (mul_ne_zero hql_pos.ne' hsu_pos.ne')).const_mul (-2 : ℝ)
        have hfun : (fun x : ℝ => -((2 : ℝ) / (Real.sqrt (q * lam) * Real.sqrt x))) =
            (fun x : ℝ => (-2 : ℝ) * (Real.sqrt (q * lam) * Real.sqrt x)⁻¹) := by
          ext x; ring
        rw [hfun]
        have hder_eq : (-2 : ℝ) * (-(Real.sqrt (q * lam) * (1 / (2 * Real.sqrt u))) /
            (Real.sqrt (q * lam) * Real.sqrt u) ^ 2) =
            (Real.sqrt (q * lam) * (u * Real.sqrt u))⁻¹ := by
          have hsq_sq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
          have hql_ne : Real.sqrt (q * lam) ≠ 0 := hql_pos.ne'
          have hsu_ne : Real.sqrt u ≠ 0 := hsu_pos.ne'
          have hu_ne : u ≠ 0 := hu_pos.ne'
          field_simp [hql_ne, hsu_ne, hu_ne]
          nlinarith [hsq_sq]
        rw [← hder_eq]
        exact hinv
      have hle_end : u0 ≤ u0 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hint : ∫ u in u0..(u0 + (n : ℝ)), (Real.sqrt (q * lam) * (u * Real.sqrt u))⁻¹ =
          2 / (Real.sqrt (q * lam) * Real.sqrt u0) -
            2 / (Real.sqrt (q * lam) * Real.sqrt (u0 + (n : ℝ))) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle_end]
              exact hcont.integrableOn_Icc)]
        ring
      have hnn : ∀ u ∈ Icc u0 (u0 + (n : ℝ)),
          0 ≤ (Real.sqrt (q * lam) * (u * Real.sqrt u))⁻¹ := fun u hu => by
        have : 0 < u := lt_of_lt_of_le hu0 hu.1; positivity
      have heq :
          ∫⁻ u in Icc u0 (u0 + (n : ℝ)),
            ENNReal.ofReal ((Real.sqrt (q * lam) * (u * Real.sqrt u))⁻¹) =
          ENNReal.ofReal (∫ u in Icc u0 (u0 + (n : ℝ)),
            (Real.sqrt (q * lam) * (u * Real.sqrt u))⁻¹) :=
        (ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
          (ae_restrict_of_forall_mem measurableSet_Icc hnn)).symm
      rw [heq, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_end, hint]
      apply ENNReal.ofReal_le_ofReal
      have hsub_nn : 0 ≤ 2 / (Real.sqrt (q * lam) * Real.sqrt (u0 + (n : ℝ))) := by positivity
      have hprod : Real.sqrt (q * lam) * Real.sqrt u0 = lam := by
        rw [← Real.sqrt_mul (by positivity)]
        have : q * lam * u0 = lam ^ 2 := by dsimp only [u0]; field_simp [ne_of_gt hq]
        rw [this, Real.sqrt_sq hlam.le]
      rw [hprod]
      linarith
    calc ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (g u)
        ≤ ∫⁻ u in (Icc (0 : ℝ) u0 ∪ Ici u0), ENNReal.ofReal (g u) :=
          lintegral_mono_set hsplit_Ici
      _ ≤ (∫⁻ u in Icc (0 : ℝ) u0, ENNReal.ofReal (g u)) +
            (∫⁻ u in Ici u0, ENNReal.ofReal (g u)) :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (1 / lam) + ENNReal.ofReal (2 / lam) := add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (3 / lam) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hsplit : (univ : Set ℝ) = Ici (0 : ℝ) ∪ Iic (0 : ℝ) := by ext u; simp
  have hIic : ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal (g |u|) =
      ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (g u) := by
    have h1 : ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal (g |u|) =
        ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal (g (-u)) :=
      setLIntegral_congr_fun measurableSet_Iic fun u hu => by rw [abs_of_nonpos (mem_Iic.mp hu)]
    rw [h1, ← lintegral_indicator measurableSet_Iic, ← lintegral_neg_eq_self,
      ← lintegral_indicator measurableSet_Ici]
    congr 1; ext u
    by_cases hu : 0 ≤ u
    · have h1' : -u ∈ Iic (0 : ℝ) := by simp [hu]
      have h2' : u ∈ Ici (0 : ℝ) := hu
      simp [Set.indicator_of_mem h1', Set.indicator_of_mem h2']
    · have h1' : -u ∉ Iic (0 : ℝ) := by simp [hu]
      have h2' : u ∉ Ici (0 : ℝ) := hu
      simp [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2']
  have hIci' : ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (g |u|) =
      ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (g u) :=
    setLIntegral_congr_fun measurableSet_Ici fun u hu => by rw [abs_of_nonneg (mem_Ici.mp hu)]
  calc ∫⁻ u : ℝ, ENNReal.ofReal (g |u|)
      = ∫⁻ u in (Ici (0 : ℝ) ∪ Iic (0 : ℝ)), ENNReal.ofReal (g |u|) := by rw [← hsplit]; simp
    _ ≤ (∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (g |u|)) +
          (∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal (g |u|)) := lintegral_union_le _ _ _
    _ = (∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (g u)) +
          (∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (g u)) := by rw [hIci', hIic]
    _ ≤ ENNReal.ofReal (3 / lam) + ENNReal.ofReal (3 / lam) := add_le_add hIci hIci
    _ = ENNReal.ofReal (6 / lam) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

namespace ExtendedBackground

variable (B : ExtendedBackground)

/-- Mass bound for the integrand `H_t` of `\cW_{p,q}(X, Y)` at time `t ∈ [-Tbar, T]`:
`E_Y[H_t] ≤ B.Cf * unitBallVolumeR3² * C3⁶ * q²`. -/
lemma WIntegrand_mass_le {t : ℝ} (ht : t ∈ Icc (-B.Tbar) B.T)
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    (Xpos Xvel : ℝ → R3) :
    ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t
          ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) := by
  let h : PhasePoint → ℝ≥0∞ := fun w =>
    if ‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q then
      ENNReal.ofReal ((p ^ 3 * q)⁻¹)
    else 0
  have hh_meas : Measurable h := by
    have hset : MeasurableSet {w : PhasePoint | ‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q} :=
      (measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const).inter
        (measurableSet_le (measurable_const.sub measurable_snd).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  change ∫⁻ z : PhasePoint, h (B.Ψ 0 t z) ∂(phaseDensity (B.f 0)) ≤ _
  rw [← lintegral_map hh_meas (B.hΨ_meas 0 t), B.hΨ_transport t ht]
  unfold phaseDensity
  rw [lintegral_withDensity_eq_lintegral_mul _ (B.hfExt_meas t).ennreal_ofReal hh_meas]
  have hCf_le : ∫⁻ w : PhasePoint, ENNReal.ofReal (B.fExt t w) * h w ≤
      ENNReal.ofReal B.Cf * ∫⁻ w : PhasePoint, h w := by
    rw [← lintegral_const_mul _ hh_meas]
    exact lintegral_mono fun w => by gcongr; exact B.hfExt_bound t ht w
  refine hCf_le.trans ?_
  have hprod : ∫⁻ w : PhasePoint, h w =
      ENNReal.ofReal ((p ^ 3 * q)⁻¹) *
        (volume (Metric.closedBall (Xpos t) (C3 * p)) *
          volume (Metric.closedBall (Xvel t) (C3 * q))) := by
    let S : Set PhasePoint :=
      Metric.closedBall (Xpos t) (C3 * p) ×ˢ Metric.closedBall (Xvel t) (C3 * q)
    have hS_meas : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
    have heq : h = S.indicator (fun _ => ENNReal.ofReal ((p ^ 3 * q)⁻¹)) := by
      ext w
      by_cases hw : w ∈ S
      · have h1 : ‖Xpos t - w.1‖ ≤ C3 * p := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw.1
        have h2 : ‖Xvel t - w.2‖ ≤ C3 * q := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
        simp [h, Set.indicator_of_mem hw, h1, h2]
      · have hnot : ¬ (‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q) := by
          intro ⟨h1, h2⟩
          apply hw
          exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1,
                 by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h2⟩
        simp [h, Set.indicator_of_notMem hw, hnot]
    rw [heq, lintegral_indicator hS_meas, setLIntegral_const,
      Measure.volume_eq_prod, Measure.prod_prod]
  rw [hprod, volume_closedBall_R3 (Xpos t) (by positivity), volume_closedBall_R3 (Xvel t) (by positivity)]
  rw [← ENNReal.ofReal_mul (by have := unitBallVolumeR3_pos; positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul B.hCf.le]
  apply le_of_eq; congr 1
  field_simp [ne_of_gt hp, ne_of_gt hq]

/-- Two-time density bound for `H_t` against any measurable `h : R3 → ℝ≥0∞` evaluated at `Y(t')`. -/
lemma WIntegrand_two_time_le {t t' : ℝ}
    (ht : t ∈ Icc (-B.Tbar) B.T) (ht' : t' ∈ Icc (-B.Tbar) B.T) (hne : t ≠ t')
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    (Xpos Xvel : ℝ → R3) {h : R3 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t *
          h (B.Ψ 0 t' z).1 ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * |t - t'| ^ 3)) *
        ∫⁻ y : R3, h y := by
  let g : R3 × R3 → ℝ≥0∞ := fun xy =>
    (if ‖Xpos t - xy.1‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * h xy.2
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun xy : R3 × R3 =>
        if ‖Xpos t - xy.1‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) :=
      measurable_const.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    exact h1.mul (hh.comp measurable_snd)
  have hle : ∫⁻ z : PhasePoint,
      WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t *
        h (B.Ψ 0 t' z).1 ∂(phaseDensity (B.f 0)) ≤
      ∫⁻ z : PhasePoint, g ((B.Ψ 0 t z).1, (B.Ψ 0 t' z).1) ∂(phaseDensity (B.f 0)) := by
    refine lintegral_mono fun z => ?_
    dsimp only [g, WIntegrand]
    gcongr
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 h1.1)
    · exact zero_le
    · exact le_rfl
  refine hle.trans ((B.two_time_lintegral_le ht ht' hne hg_meas).trans ?_)
  have hint_g : ∫⁻ x : R3, ∫⁻ y : R3, g (x, y) =
      ENNReal.ofReal (unitBallVolumeR3 * C3 ^ 3 / q) * ∫⁻ y : R3, h y := by
    have h1 : ∀ x : R3, ∫⁻ y : R3, g (x, y) =
        (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * ∫⁻ y : R3, h y :=
      fun x => by
        dsimp only [g]
        exact lintegral_const_mul' (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) h
          (by split_ifs <;> simp)
    simp_rw [h1]
    have hball : ∀ x : R3,
        (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * (∫⁻ y : R3, h y) =
        (Metric.closedBall (Xpos t) (C3 * p)).indicator
          (fun _ => ENNReal.ofReal ((p ^ 3 * q)⁻¹) * ∫⁻ y : R3, h y) x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (Xpos t) (C3 * p)
      · have : ‖Xpos t - x‖ ≤ C3 * p := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        simp [Set.indicator_of_mem hx, this]
      · have : ¬ ‖Xpos t - x‖ ≤ C3 * p := by
          intro h1; apply hx; rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1
        simp [Set.indicator_of_notMem hx, this]
    simp_rw [hball]
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const,
      volume_closedBall_R3 (Xpos t) (by positivity), mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp [ne_of_gt hp, ne_of_gt hq]
  rw [hint_g, ← mul_assoc, ← ENNReal.ofReal_mul (by have := B.hCf; positivity)]
  apply le_of_eq; congr 2
  have hd_pos : 0 < |t - t'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  field_simp [ne_of_gt hq, ne_of_gt hd_pos]

/-- Characteristics starting in `support (B.f 0)` are `(B.C0 + B.Emax)`-Lipschitz on `[-Tbar, T]`. -/
lemma flow_pos_lipschitz_on_support {z : PhasePoint} (hz : B.f 0 z ≠ 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (-B.Tbar) B.T) (hs₂ : s₂ ∈ Icc (-B.Tbar) B.T) :
    ‖(B.Ψ 0 s₁ z).1 - (B.Ψ 0 s₂ z).1‖ ≤ (B.C0 + B.Emax) * |s₁ - s₂| := by
  have hz_supp := B.hf_support 0 ⟨le_rfl, B.hT.le⟩ z hz
  have hv0 : ‖z.2‖ ≤ B.C0 := by linarith [norm_nonneg z.1]
  have h0_mem : (0 : ℝ) ∈ Icc (-B.Tbar) B.T := ⟨by linarith [B.hTbar], B.hT.le⟩
  have hvel_bound : ∀ u ∈ Icc (-B.Tbar) B.T, ‖(B.Ψ 0 u z).2‖ ≤ B.C0 + B.Emax := by
    intro u hu
    have hode : (B.Ψ 0 u z).2 - z.2 = ∫ r in (0 : ℝ)..u, B.EExt r (B.Ψ 0 r z).1 := by
      simpa only [EExt] using B.hΨ_ode_vel 0 h0_mem u hu z
    have hE_le : ∀ r ∈ uIoc (0 : ℝ) u, ‖B.EExt r (B.Ψ 0 r z).1‖ ≤ B.Emax := by
      intro r hr
      have hr_mem : r ∈ Icc (-B.Tbar) B.T := uIcc_subset_Icc h0_mem hu (uIoc_subset_uIcc hr)
      unfold EExt
      split_ifs with hneg
      · rw [norm_zero]; exact B.hEmax
      · exact B.hE_bound r ⟨le_of_not_gt hneg, hr_mem.2⟩ _
    have hint_le : ‖(B.Ψ 0 u z).2 - z.2‖ ≤ B.Emax * |u - 0| := by
      rw [hode]
      exact intervalIntegral.norm_integral_le_of_norm_le_const hE_le
    have habs_le : |u - 0| ≤ 1 := by
      rw [sub_zero, abs_le]
      exact ⟨by linarith [hu.1, B.hTbar_le, B.hT_le_one], hu.2.trans B.hT_le_one⟩
    have htri : ‖(B.Ψ 0 u z).2‖ ≤ ‖z.2‖ + ‖(B.Ψ 0 u z).2 - z.2‖ := by
      have h := norm_add_le z.2 ((B.Ψ 0 u z).2 - z.2)
      have heq : z.2 + ((B.Ψ 0 u z).2 - z.2) = (B.Ψ 0 u z).2 := by abel
      rwa [heq] at h
    nlinarith [B.hEmax]
  have hsub1 : (B.Ψ 0 s₁ z).1 - z.1 = ∫ u in (0 : ℝ)..s₁, (B.Ψ 0 u z).2 :=
    B.hΨ_ode_pos 0 h0_mem s₁ hs₁ z
  have hsub2 : (B.Ψ 0 s₂ z).1 - z.1 = ∫ u in (0 : ℝ)..s₂, (B.Ψ 0 u z).2 :=
    B.hΨ_ode_pos 0 h0_mem s₂ hs₂ z
  have hint1 : IntervalIntegrable (fun u => (B.Ψ 0 u z).2) volume 0 s₁ :=
    ((B.hΨ_cont_vel 0 h0_mem z).mono (uIcc_subset_Icc h0_mem hs₁)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun u => (B.Ψ 0 u z).2) volume 0 s₂ :=
    ((B.hΨ_cont_vel 0 h0_mem z).mono (uIcc_subset_Icc h0_mem hs₂)).intervalIntegrable
  have hdiff : (B.Ψ 0 s₁ z).1 - (B.Ψ 0 s₂ z).1 = ∫ u in s₂..s₁, (B.Ψ 0 u z).2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hint2
      (((B.hΨ_cont_vel 0 h0_mem z).mono (uIcc_subset_Icc hs₂ hs₁)).intervalIntegrable)
    have h2 : (B.Ψ 0 s₁ z).1 - (B.Ψ 0 s₂ z).1 =
        ((B.Ψ 0 s₁ z).1 - z.1) - ((B.Ψ 0 s₂ z).1 - z.1) := by abel
    rw [h2, hsub1, hsub2, ← h1]
    abel
  rw [hdiff]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
    hvel_bound u (uIcc_subset_Icc hs₂ hs₁ (uIoc_subset_uIcc hu))

/-- **Lemma `l:two` (`eq:Wone`)**: `E_Y[W_{p,q}(X, Y)] ≤ C * q² * volume J`. -/
theorem lemma_2_2_Wone {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    {Xpos Xvel : ℝ → R3} (hXpos : Measurable Xpos) (hXvel : Measurable Xvel) :
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
          ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) * volume J := by
  have hmeas_joint : Measurable (fun p' : PhasePoint × ℝ =>
      WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s p'.1).1) (fun s => (B.Ψ 0 s p'.1).2) p'.2) := by
    have hpos_m : Measurable (fun p' : PhasePoint × ℝ => (B.Ψ 0 p'.2 p'.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p' : PhasePoint × ℝ => (B.Ψ 0 p'.2 p'.1).2) :=
      measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p' : PhasePoint × ℝ |
        ‖Xpos p'.2 - (B.Ψ 0 p'.2 p'.1).1‖ ≤ C3 * p ∧ ‖Xvel p'.2 - (B.Ψ 0 p'.2 p'.1).2‖ ≤ C3 * q} :=
      (measurableSet_le ((hXpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
        (measurableSet_le ((hXvel.comp measurable_snd).sub hvel_m).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  have : SFinite (phaseDensity (B.f 0)) := sFinite_phaseDensity (B.f 0)
  unfold WTest
  rw [lintegral_lintegral_swap hmeas_joint.aemeasurable]
  calc ∫⁻ t in J, ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t
          ∂(phaseDensity (B.f 0))
      ≤ ∫⁻ _ in J, ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) :=
        setLIntegral_mono' hJ_meas fun t ht =>
          B.WIntegrand_mass_le (hJ_sub ht) hC3 hp hq Xpos Xvel
    _ = ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) * volume J := by simp

/-- Constant for Lemma `l:two` (`eq:WB2`). -/
noncomputable def C_WB2 (C3 : ℝ) : ℝ :=
  36 * max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
    (17 * B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 3)

lemma C_WB2_nonneg {C3 : ℝ} (hC3 : 0 < C3) : 0 ≤ B.C_WB2 C3 := by
  unfold C_WB2
  have h1 : 0 ≤ B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 := by
    have := B.hCf; have := unitBallVolumeR3_pos; positivity
  exact mul_nonneg (by norm_num) (le_trans h1 (le_max_left _ _))

/-- **Lemma `l:two` (`eq:WB2`)**: `E_Y[W_{p,q}(X, Y) * B_λ(Y, Z)²] ≤ (C_WB2 / b²) * volume J`. -/
theorem lemma_2_2_WB2 {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b lam p q : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hlam : 0 < lam) (hp : 0 < p) (hq : 0 < q)
    {Xpos Xvel Zpos : ℝ → R3} (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) :
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) * volume J := by
  let μ0 : Measure PhasePoint := phaseDensity (B.f 0)
  have : SFinite μ0 := sFinite_phaseDensity (B.f 0)
  let H : ℝ → PhasePoint → ℝ≥0∞ := fun t z =>
    WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t
  let G : ℝ → PhasePoint → ℝ≥0∞ := fun t' z =>
    BIntegrand lam (fun s => (B.Ψ 0 s z).1) Zpos t'
  have hH_joint : Measurable (fun p' : PhasePoint × ℝ => H p'.2 p'.1) := by
    have hpos_m : Measurable (fun p' : PhasePoint × ℝ => (B.Ψ 0 p'.2 p'.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p' : PhasePoint × ℝ => (B.Ψ 0 p'.2 p'.1).2) :=
      measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p' : PhasePoint × ℝ |
        ‖Xpos p'.2 - (B.Ψ 0 p'.2 p'.1).1‖ ≤ C3 * p ∧ ‖Xvel p'.2 - (B.Ψ 0 p'.2 p'.1).2‖ ≤ C3 * q} :=
      (measurableSet_le ((hXpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
        (measurableSet_le ((hXvel.comp measurable_snd).sub hvel_m).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  have hG_joint : Measurable (fun p' : PhasePoint × ℝ => G p'.2 p'.1) := by
    have hpos_m : Measurable (fun p' : PhasePoint × ℝ => (B.Ψ 0 p'.2 p'.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    exact ENNReal.measurable_ofReal.comp
      ((((measurable_const.add (hpos_m.sub (hZpos.comp measurable_snd)).norm).pow_const 2)).inv)
  have hB_meas : Measurable (fun z : PhasePoint => (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2) := by
    have h1 : Measurable (fun z : PhasePoint => ∫⁻ t' in J, G t' z) :=
      hG_joint.lintegral_prod_right'
    exact (measurable_const.mul h1).pow_const 2
  -- Swap `∫⁻ z` and `∫⁻ t in J`.
  have hstep1 :
      ∫⁻ z : PhasePoint,
          WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
            (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 ∂μ0 =
        ∫⁻ t in J, ∫⁻ z : PhasePoint,
          H t z * (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 ∂μ0 := by
    have hrew : ∀ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 =
        ∫⁻ t in J, H t z * (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 := fun z => by
      have hHz : Measurable (fun t => H t z) :=
        Measurable.of_uncurry_left (f := fun z t => H t z) hH_joint
      dsimp only [WTest, H]
      exact (lintegral_mul_const _ hHz).symm
    simp_rw [hrew]
    have hprod_m : Measurable (fun p' : PhasePoint × ℝ =>
        H p'.2 p'.1 * (BTest J b lam (fun s => (B.Ψ 0 s p'.1).1) Zpos) ^ 2) :=
      hH_joint.mul (hB_meas.comp measurable_fst)
    exact lintegral_lintegral_swap (f := fun z t => H t z * (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2)
      hprod_m.aemeasurable
  rw [hstep1]
  -- Bound the inner integral for each `t ∈ J`.
  let M : ℝ := max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
    (17 * B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 3)
  have hM_pos : 0 < M := lt_of_lt_of_le (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)
    (le_max_left _ _)
  have hinner : ∀ t ∈ J,
      ∫⁻ z : PhasePoint, H t z * (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 ∂μ0 ≤
        ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) := by
    intro t htJ
    have ht : t ∈ Icc (-B.Tbar) B.T := hJ_sub htJ
    -- Rewrite `∫⁻ z, H t z * (BTest)^2 ∂μ0` via `μt = μ0.withDensity (H t)` and expand the square.
    let μt : Measure PhasePoint := μ0.withDensity (H t)
    have : SFinite μt := by unfold μt; infer_instance
    have hHt_meas : Measurable (H t) :=
      Measurable.of_uncurry_right (f := fun z t => H t z) hH_joint
    have hG_z : ∀ t', Measurable (G t') := fun t' =>
      Measurable.of_uncurry_right (f := fun z t' => G t' z) hG_joint
    have hG_t : ∀ z, Measurable (fun t' => G t' z) := fun z =>
      Measurable.of_uncurry_left (f := fun z t' => G t' z) hG_joint
    have hsq_exp :
        ∫⁻ z : PhasePoint, H t z * (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 ∂μ0 =
          ENNReal.ofReal (lam / b) ^ 2 *
            ∫⁻ t₁ in J, ∫⁻ t₂ in J, ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt := by
      have h1 : ∀ z : PhasePoint,
          (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 =
            ENNReal.ofReal (lam / b) ^ 2 *
              ∫⁻ t₁ in J, ∫⁻ t₂ in J, G t₁ z * G t₂ z := fun z => by
        unfold BTest
        rw [mul_pow]
        congr 1
        rw [sq]
        dsimp only [G]
        rw [← lintegral_mul_const _ (hG_t z)]
        congr 1; ext t₁
        rw [lintegral_const_mul _ (hG_t z)]
      have hG2_z : Measurable (fun z : PhasePoint => ∫⁻ t₁ in J, ∫⁻ t₂ in J, G t₁ z * G t₂ z) := by
        have h1' : Measurable (fun z => ∫⁻ t' in J, G t' z) := hG_joint.lintegral_prod_right'
        have heq : (fun z => ∫⁻ t₁ in J, ∫⁻ t₂ in J, G t₁ z * G t₂ z) =
            (fun z => (∫⁻ t' in J, G t' z) * (∫⁻ t' in J, G t' z)) := by
          ext z
          rw [← lintegral_mul_const _ (hG_t z)]
          congr 1; ext t₁; rw [lintegral_const_mul _ (hG_t z)]
        rw [heq]; exact h1'.mul h1'
      simp_rw [h1, ← mul_assoc, mul_comm (H t _) (ENNReal.ofReal (lam / b) ^ 2), mul_assoc]
      rw [lintegral_const_mul' (ENNReal.ofReal (lam / b) ^ 2) _ (by simp)]
      congr 1
      have hwd := lintegral_withDensity_eq_lintegral_mul μ0 hHt_meas hG2_z
      simp only [Pi.mul_apply] at hwd
      rw [← hwd]
      -- Swap `∫⁻ z ∂μt` with `∫⁻ t₁ in J` and `∫⁻ t₂ in J`.
      have hG2_joint : Measurable (fun p' : PhasePoint × ℝ => ∫⁻ t₂ in J, G p'.2 p'.1 * G t₂ p'.1) := by
        have : (fun p' : PhasePoint × ℝ => ∫⁻ t₂ in J, G p'.2 p'.1 * G t₂ p'.1) =
            (fun p' : PhasePoint × ℝ => G p'.2 p'.1 * ∫⁻ t₂ in J, G t₂ p'.1) := by
          ext ⟨z, t₁⟩
          exact lintegral_const_mul _ (hG_t z)
        rw [this]
        exact hG_joint.mul (hG_joint.lintegral_prod_right'.comp measurable_fst)
      rw [lintegral_lintegral_swap (f := fun z t₁ => ∫⁻ t₂ in J, G t₁ z * G t₂ z) hG2_joint.aemeasurable]
      congr 1; ext t₁
      have hG12_m : Measurable (fun p' : PhasePoint × ℝ => G t₁ p'.1 * G p'.2 p'.1) :=
        ((hG_z t₁).comp measurable_fst).mul hG_joint
      exact lintegral_lintegral_swap (f := fun z t₂ => G t₁ z * G t₂ z) hG12_m.aemeasurable
    rw [hsq_exp]
    -- Apply Cauchy-Schwarz in `z` with respect to `μt`.
    let Φ : ℝ → ℝ≥0∞ := fun t' => (∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt) ^ (1 / 2 : ℝ)
    have hCS : ∀ t₁ t₂ : ℝ,
        ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt ≤ Φ t₁ * Φ t₂ := by
      intro t₁ t₂
      have hpq : Real.HolderConjugate (2 : ℝ) 2 := by
        constructor <;> norm_num
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μt hpq
        (hG_z t₁).aemeasurable (hG_z t₂).aemeasurable
      simpa [Φ, ENNReal.rpow_two] using h
    have hfactor :
        ∫⁻ t₁ in J, ∫⁻ t₂ in J, ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt ≤
          (∫⁻ t' in J, Φ t') ^ 2 := by
      calc ∫⁻ t₁ in J, ∫⁻ t₂ in J, ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt
          ≤ ∫⁻ t₁ in J, ∫⁻ t₂ in J, Φ t₁ * Φ t₂ :=
            lintegral_mono fun t₁ => lintegral_mono fun t₂ => hCS t₁ t₂
        _ = ∫⁻ t₁ in J, Φ t₁ * ∫⁻ t₂ in J, Φ t₂ := by
            congr 1; ext t₁; rw [lintegral_const_mul'' _ (by
              have hsq_m : Measurable (fun p' : PhasePoint × ℝ => (G p'.2 p'.1) ^ 2) :=
                hG_joint.pow_const 2
              exact (hsq_m.lintegral_prod_left'.pow_const _).aemeasurable)]
        _ = (∫⁻ t' in J, Φ t') ^ 2 := by
            rw [sq, lintegral_mul_const'' _ (by
              have hsq_m : Measurable (fun p' : PhasePoint × ℝ => (G p'.2 p'.1) ^ 2) :=
                hG_joint.pow_const 2
              exact (hsq_m.lintegral_prod_left'.pow_const _).aemeasurable)]
    -- Bound `Φ t'` for `t' ∈ J` with `t' ≠ t` by `√M * min(q / lam², (√(q*lam) * |t-t'| * √|t-t'|)⁻¹)`.
    have hΦ_le : ∀ t' ∈ J, t' ≠ t →
        Φ t' ≤ ENNReal.ofReal (Real.sqrt M) *
          ENNReal.ofReal (min (q / lam ^ 2)
            ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) := by
      intro t' ht'J hne
      have ht' : t' ∈ Icc (-B.Tbar) B.T := hJ_sub ht'J
      have hG2_eq : ∀ z : PhasePoint, (G t' z) ^ 2 =
          ENNReal.ofReal (((lam + ‖(B.Ψ 0 t' z).1 - Zpos t'‖) ^ 4)⁻¹) := fun z => by
        dsimp only [G, BIntegrand]
        rw [sq, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [← mul_inv, ← pow_add]
      have hint_eq : ∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt =
          ∫⁻ z : PhasePoint, H t z * ENNReal.ofReal (((lam + ‖(B.Ψ 0 t' z).1 - Zpos t'‖) ^ 4)⁻¹) ∂μ0 := by
        simp_rw [hG2_eq]
        exact lintegral_withDensity_eq_lintegral_mul _ hHt_meas (by
          have hpos_m : Measurable (fun z : PhasePoint => (B.Ψ 0 t' z).1) :=
            measurable_fst.comp (B.hΨ_meas 0 t')
          exact ENNReal.measurable_ofReal.comp
            (((measurable_const.add (hpos_m.sub measurable_const).norm).pow_const 4).inv))
      -- Bound 1 (mass bound): `≤ M * q² / lam⁴`.
      have hb1 : ∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt ≤ ENNReal.ofReal (M * (q / lam ^ 2) ^ 2) := by
        rw [hint_eq]
        calc ∫⁻ z : PhasePoint,
              H t z * ENNReal.ofReal (((lam + ‖(B.Ψ 0 t' z).1 - Zpos t'‖) ^ 4)⁻¹) ∂μ0
            ≤ ∫⁻ z : PhasePoint, H t z * ENNReal.ofReal ((lam ^ 4)⁻¹) ∂μ0 := by
              refine lintegral_mono fun z => ?_
              gcongr
              exact le_add_of_nonneg_right (norm_nonneg _)
          _ = (∫⁻ z : PhasePoint, H t z ∂μ0) * ENNReal.ofReal ((lam ^ 4)⁻¹) :=
              lintegral_mul_const _ hHt_meas
          _ ≤ ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) *
                ENNReal.ofReal ((lam ^ 4)⁻¹) := by
              gcongr; exact B.WIntegrand_mass_le ht hC3 hp hq Xpos Xvel
          _ ≤ ENNReal.ofReal (M * (q / lam ^ 2) ^ 2) := by
              rw [← ENNReal.ofReal_mul (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hM1 : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 ≤ M := le_max_left _ _
              have : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2 * (lam ^ 4)⁻¹ =
                  (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) * (q / lam ^ 2) ^ 2 := by
                field_simp [ne_of_gt hlam]
              rw [this]
              exact mul_le_mul_of_nonneg_right hM1 (by positivity)
      -- Bound 2 (two-time density + 3D integral): `≤ M / (q * lam * |t - t'|³)`.
      have hb2 : ∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt ≤
          ENNReal.ofReal (M * ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹) ^ 2) := by
        rw [hint_eq]
        have hh_m : Measurable (fun y : R3 => ENNReal.ofReal (((lam + ‖y - Zpos t'‖) ^ 4)⁻¹)) :=
          ENNReal.measurable_ofReal.comp
            (((measurable_const.add (measurable_id.sub measurable_const).norm).pow_const 4).inv)
        calc ∫⁻ z : PhasePoint,
              H t z * ENNReal.ofReal (((lam + ‖(B.Ψ 0 t' z).1 - Zpos t'‖) ^ 4)⁻¹) ∂μ0
            ≤ ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 /
                (q * |t - t'| ^ 3)) *
                ∫⁻ y : R3, ENNReal.ofReal (((lam + ‖y - Zpos t'‖) ^ 4)⁻¹) :=
              B.WIntegrand_two_time_le ht ht' hne.symm hC3 hp hq Xpos Xvel hh_m
          _ ≤ ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 /
                (q * |t - t'| ^ 3)) * ENNReal.ofReal (17 * unitBallVolumeR3 / lam) := by
              gcongr; exact lintegral_inv_add_norm_pow_four_le hlam (Zpos t')
          _ ≤ ENNReal.ofReal (M * ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹) ^ 2) := by
              rw [← ENNReal.ofReal_mul (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hd_pos : 0 < |t - t'| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
              have hM2 : 17 * B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 3 ≤ M :=
                le_max_right _ _
              have hsq_id : ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹) ^ 2 =
                  (q * lam * |t - t'| ^ 3)⁻¹ := by
                rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd_pos.le]
                congr 1
              rw [hsq_id]
              have hrew : B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 /
                    (q * |t - t'| ^ 3) * (17 * unitBallVolumeR3 / lam) =
                  (17 * B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 3) *
                    (q * lam * |t - t'| ^ 3)⁻¹ := by
                field_simp [ne_of_gt hq, ne_of_gt hlam, ne_of_gt hd_pos]
              rw [hrew]
              exact mul_le_mul_of_nonneg_right hM2 (by positivity)
      -- Take square root of `min hb1 hb2`.
      have hmin : ∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt ≤
          ENNReal.ofReal (M * (min (q / lam ^ 2)
            ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) ^ 2) := by
        by_cases hcmp : q / lam ^ 2 ≤ (Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹
        · rw [min_eq_left hcmp]; exact hb1
        · rw [min_eq_right (le_of_not_ge hcmp)]; exact hb2
      have hmin_nn : 0 ≤ min (q / lam ^ 2)
          ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹) := by
        refine le_min (by positivity) (by positivity)
      calc Φ t'
          ≤ (ENNReal.ofReal (M * (min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) ^ 2)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hmin (by norm_num)
        _ = ENNReal.ofReal ((M * (min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) ^ 2) ^ (1 / 2 : ℝ)) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        _ = ENNReal.ofReal (Real.sqrt M * min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) := by
            congr 1
            rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hM_pos.le, Real.sqrt_sq hmin_nn]
        _ = ENNReal.ofReal (Real.sqrt M) * ENNReal.ofReal (min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) :=
            ENNReal.ofReal_mul (Real.sqrt_nonneg M)
    -- Integrate `Φ` over `J` (ignoring `{t}` of measure zero).
    have hIntΦ : ∫⁻ t' in J, Φ t' ≤ ENNReal.ofReal (Real.sqrt M * (6 / lam)) := by
      have hae : ∀ᵐ t' ∂(volume.restrict J),
          Φ t' ≤ ENNReal.ofReal (Real.sqrt M) *
            ENNReal.ofReal (min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) := by
        have hne_ae : ∀ᵐ t' ∂(volume.restrict J), t' ≠ t :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [ae_restrict_mem hJ_meas, hne_ae] with t' ht'J hne
        exact hΦ_le t' ht'J hne
      calc ∫⁻ t' in J, Φ t'
          ≤ ∫⁻ t' in J, ENNReal.ofReal (Real.sqrt M) *
              ENNReal.ofReal (min (q / lam ^ 2)
                ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) :=
            lintegral_mono_ae hae
        _ ≤ ∫⁻ t' : ℝ, ENNReal.ofReal (Real.sqrt M) *
              ENNReal.ofReal (min (q / lam ^ 2)
                ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) :=
            setLIntegral_le_lintegral J _
        _ = ENNReal.ofReal (Real.sqrt M) * ∫⁻ t' : ℝ,
              ENNReal.ofReal (min (q / lam ^ 2)
                ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (Real.sqrt M) * ENNReal.ofReal (6 / lam) := by
            gcongr; exact lintegral_min_WB2_le hlam hq t
        _ = ENNReal.ofReal (Real.sqrt M * (6 / lam)) :=
            (ENNReal.ofReal_mul (Real.sqrt_nonneg M)).symm
    calc ENNReal.ofReal (lam / b) ^ 2 *
            ∫⁻ t₁ in J, ∫⁻ t₂ in J, ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt
        ≤ ENNReal.ofReal (lam / b) ^ 2 * (∫⁻ t' in J, Φ t') ^ 2 := by gcongr
      _ ≤ ENNReal.ofReal (lam / b) ^ 2 * (ENNReal.ofReal (Real.sqrt M * (6 / lam))) ^ 2 := by
          gcongr
      _ = ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hC_eq : B.C_WB2 C3 = 36 * M := rfl
          rw [hC_eq, mul_pow, Real.sq_sqrt hM_pos.le]
          field_simp [ne_of_gt hlam, ne_of_gt hb]; ring
  calc ∫⁻ t in J, ∫⁻ z : PhasePoint,
        H t z * (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 ∂μ0
      ≤ ∫⁻ _ in J, ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) :=
        setLIntegral_mono' hJ_meas hinner
    _ = ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) * volume J := by simp

/-- Constant for Lemma `l:two` (`eq:WW`). -/
noncomputable def C_WW (C3 L Rmax : ℝ) : ℝ :=
  let M : ℝ := max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
    (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6)
  let K : ℝ := max (2 * C3) (B.C0 + B.Emax + L)
  64 * M * K ^ 2 * max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2)

/-- **Lemma `l:two` (`eq:WW`)**: for `l = max (p / q') (p' / q) ≥ b` and `l_* = min 1 l`,
`E_Y[W_{p,q}(X, Y) * W_{p',q'}(Y, Z)] ≤ (C_WW * b / (q * q' * l)) * B_{l_*}(X, Z)`. -/
theorem lemma_2_2_WW {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b p q p' q' L Rmax : ℝ}
    (hC3 : 0 < C3) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hq1 : q ≤ 1)
    (hp' : 0 < p') (hq' : 0 < q') (hq'1 : q' ≤ 1)
    (hl_ge : b ≤ max (p / q') (p' / q))
    (_hL : 0 ≤ L) (hRmax : 0 ≤ Rmax)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax) :
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
            ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * max (p / q') (p' / q))) *
        BTest J b (min 1 (max (p / q') (p' / q))) Xpos Zpos := by
  let μ0 : Measure PhasePoint := phaseDensity (B.f 0)
  have : SFinite μ0 := sFinite_phaseDensity (B.f 0)
  let l : ℝ := max (p / q') (p' / q)
  let lstar : ℝ := min 1 l
  have hl_pos : 0 < l := lt_of_lt_of_le hb hl_ge
  have hlstar_pos : 0 < lstar := lt_min zero_lt_one hl_pos
  let H : ℝ → PhasePoint → ℝ≥0∞ := fun t z =>
    WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t
  let H' : ℝ → PhasePoint → ℝ≥0∞ := fun t' z =>
    WIntegrand C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel t'
  have hH_joint : Measurable (fun p0 : PhasePoint × ℝ => H p0.2 p0.1) := by
    have hpos_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).2) :=
      measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p0 : PhasePoint × ℝ |
        ‖Xpos p0.2 - (B.Ψ 0 p0.2 p0.1).1‖ ≤ C3 * p ∧ ‖Xvel p0.2 - (B.Ψ 0 p0.2 p0.1).2‖ ≤ C3 * q} :=
      (measurableSet_le ((hXpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
        (measurableSet_le ((hXvel.comp measurable_snd).sub hvel_m).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  have hH'_joint : Measurable (fun p0 : PhasePoint × ℝ => H' p0.2 p0.1) := by
    have hpos_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).2) :=
      measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p0 : PhasePoint × ℝ |
        ‖(B.Ψ 0 p0.2 p0.1).1 - Zpos p0.2‖ ≤ C3 * p' ∧ ‖(B.Ψ 0 p0.2 p0.1).2 - Zvel p0.2‖ ≤ C3 * q'} :=
      (measurableSet_le (hpos_m.sub (hZpos.comp measurable_snd)).norm measurable_const).inter
        (measurableSet_le (hvel_m.sub (hZvel.comp measurable_snd)).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  -- Swap `∫⁻ z` inside `∫⁻ t in J, ∫⁻ t' in J`.
  have hswap :
      ∫⁻ z : PhasePoint,
          WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
            WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel ∂μ0 =
        ∫⁻ t in J, ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 := by
    have hH_t : ∀ z, Measurable (fun t => H t z) := fun z =>
      Measurable.of_uncurry_left (f := fun z t => H t z) hH_joint
    have hH'_t : ∀ z, Measurable (fun t' => H' t' z) := fun z =>
      Measurable.of_uncurry_left (f := fun z t' => H' t' z) hH'_joint
    have hH_z : ∀ t, Measurable (H t) := fun t =>
      Measurable.of_uncurry_right (f := fun z t => H t z) hH_joint
    have h1 : ∀ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel =
        ∫⁻ t in J, ∫⁻ t' in J, H t z * H' t' z := fun z => by
      dsimp only [WTest, H, H']
      rw [← lintegral_mul_const _ (hH_t z)]
      congr 1; ext t
      exact (lintegral_const_mul _ (hH'_t z)).symm
    simp_rw [h1]
    have hinner_m : Measurable (fun p0 : PhasePoint × ℝ => ∫⁻ t' in J, H p0.2 p0.1 * H' t' p0.1) := by
      have : (fun p0 : PhasePoint × ℝ => ∫⁻ t' in J, H p0.2 p0.1 * H' t' p0.1) =
          (fun p0 : PhasePoint × ℝ => H p0.2 p0.1 * ∫⁻ t' in J, H' t' p0.1) := by
        ext ⟨z, t⟩
        exact lintegral_const_mul _ (hH'_t z)
      rw [this]
      exact hH_joint.mul (hH'_joint.lintegral_prod_right'.comp measurable_fst)
    rw [lintegral_lintegral_swap (f := fun z t => ∫⁻ t' in J, H t z * H' t' z) hinner_m.aemeasurable]
    congr 1; ext t
    have hprod_m : Measurable (fun p0 : PhasePoint × ℝ => H t p0.1 * H' p0.2 p0.1) :=
      ((hH_z t).comp measurable_fst).mul hH'_joint
    exact lintegral_lintegral_swap (f := fun z t' => H t z * H' t' z) hprod_m.aemeasurable
  rw [hswap]
  let M : ℝ := max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
    (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6)
  let K : ℝ := max (2 * C3) (B.C0 + B.Emax + L)
  have hM_pos : 0 < M := lt_of_lt_of_le (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)
    (le_max_left _ _)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- Pointwise bound on `∫⁻ z, H t z * H' t' z ∂μ0` for `t, t' ∈ J, t ≠ t'`.
  have hpair : ∀ t ∈ J, ∀ t' ∈ J, t ≠ t' →
      ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
        ENNReal.ofReal (64 * M / (q * q') * (((l + ‖Xpos t - Zpos t‖ / K) + |t - t'|) ^ 3)⁻¹) := by
    intro t htJ t' ht'J hne
    have ht : t ∈ Icc (-B.Tbar) B.T := hJ_sub htJ
    have ht' : t' ∈ Icc (-B.Tbar) B.T := hJ_sub ht'J
    set r : ℝ := ‖Xpos t - Zpos t‖
    set d : ℝ := |t - t'|
    have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hH_z : Measurable (H t) := Measurable.of_uncurry_right (f := fun z t => H t z) hH_joint
    have hH'_z : Measurable (H' t') := Measurable.of_uncurry_right (f := fun z t' => H' t' z) hH'_joint
    -- Case 1: `r > K * (l + d)` -> integrand vanishes a.e. under `μ0`.
    by_cases hfar : K * (l + d) < r
    · have hzero : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 = 0 := by
        unfold μ0 phaseDensity
        have hwd := lintegral_withDensity_eq_lintegral_mul volume (B.hf_meas 0).ennreal_ofReal
          (hH_z.mul hH'_z)
        simp only [Pi.mul_apply] at hwd
        rw [hwd]
        refine (lintegral_eq_zero_iff ((B.hf_meas 0).ennreal_ofReal.mul (hH_z.mul hH'_z))).mpr
          (Filter.Eventually.of_forall fun z => ?_)
        by_cases hfz : B.f 0 z = 0
        · simp [hfz]
        · by_cases hH1 : ‖Xpos t - (B.Ψ 0 t z).1‖ ≤ C3 * p
          · by_cases hH2 : ‖(B.Ψ 0 t' z).1 - Zpos t'‖ ≤ C3 * p'
            · exfalso
              have hYlip := B.flow_pos_lipschitz_on_support hfz ht ht'
              have hZlip := hZ_lip t htJ t' ht'J
              have htri : r ≤ ‖Xpos t - (B.Ψ 0 t z).1‖ + ‖(B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1‖ +
                  ‖(B.Ψ 0 t' z).1 - Zpos t'‖ + ‖Zpos t' - Zpos t‖ := by
                have heq : Xpos t - Zpos t =
                    (Xpos t - (B.Ψ 0 t z).1) + ((B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1) +
                      ((B.Ψ 0 t' z).1 - Zpos t') + (Zpos t' - Zpos t) := by abel
                dsimp only [r]; rw [heq]
                have h1 := norm_add_le ((Xpos t - (B.Ψ 0 t z).1) + ((B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1) +
                  ((B.Ψ 0 t' z).1 - Zpos t')) (Zpos t' - Zpos t)
                have h2 := norm_add_le ((Xpos t - (B.Ψ 0 t z).1) + ((B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1))
                  ((B.Ψ 0 t' z).1 - Zpos t')
                have h3 := norm_add_le (Xpos t - (B.Ψ 0 t z).1) ((B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1)
                linarith
              have hp_le : p ≤ l := le_trans (by rw [le_div_iff₀ hq']; nlinarith) (le_max_left _ _)
              have hp'_le : p' ≤ l := le_trans (by rw [le_div_iff₀ hq]; nlinarith) (le_max_right _ _)
              have hK1 : 2 * C3 ≤ K := le_max_left _ _
              have hK2 : B.C0 + B.Emax + L ≤ K := le_max_right _ _
              have hr_le : r ≤ K * (l + d) := by nlinarith
              linarith
            · have : H' t' z = 0 := by dsimp only [H', WIntegrand]; simp [hH2]
              simp [this]
          · have : H t z = 0 := by dsimp only [H, WIntegrand]; simp [hH1]
            simp [this]
      rw [hzero]; exact zero_le
    -- Case 2: `r ≤ K * (l + d)`. Combine the 3 bounds.
    · push Not at hfar
      -- Bound A: mass at `t` times sup of `H' t'`.
      have hA : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (M / (q * q') * ((p' / q) ^ 3)⁻¹) := by
        have hH'_le : ∀ z, H' t' z ≤ ENNReal.ofReal ((p' ^ 3 * q')⁻¹) := fun z => by
          dsimp only [H', WIntegrand]; split_ifs; exact le_rfl; exact zero_le
        calc ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
            ≤ ∫⁻ z : PhasePoint, H t z * ENNReal.ofReal ((p' ^ 3 * q')⁻¹) ∂μ0 :=
              lintegral_mono fun z => by gcongr; exact hH'_le z
          _ = (∫⁻ z : PhasePoint, H t z ∂μ0) * ENNReal.ofReal ((p' ^ 3 * q')⁻¹) :=
              lintegral_mul_const _ hH_z
          _ ≤ ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) *
                ENNReal.ofReal ((p' ^ 3 * q')⁻¹) := by
              gcongr; exact B.WIntegrand_mass_le ht hC3 hp hq Xpos Xvel
          _ ≤ ENNReal.ofReal (M / (q * q') * ((p' / q) ^ 3)⁻¹) := by
              rw [← ENNReal.ofReal_mul (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hM1 : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 ≤ M := le_max_left _ _
              have hrew : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2 * (p' ^ 3 * q')⁻¹ =
                  (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) * (1 / (q * q') * ((p' / q) ^ 3)⁻¹) := by
                field_simp [ne_of_gt hq, ne_of_gt hp', ne_of_gt hq']
              rw [hrew]
              have : M / (q * q') * ((p' / q) ^ 3)⁻¹ = M * (1 / (q * q') * ((p' / q) ^ 3)⁻¹) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hM1 (by positivity)
      -- Bound B: mass at `t'` times sup of `H t`.
      have hB : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (M / (q * q') * ((p / q') ^ 3)⁻¹) := by
        have hH_le : ∀ z, H t z ≤ ENNReal.ofReal ((p ^ 3 * q)⁻¹) := fun z => by
          dsimp only [H, WIntegrand]; split_ifs; exact le_rfl; exact zero_le
        have hcomm : ∀ z, H' t' z =
            WIntegrand C3 p' q' Zpos Zvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t' :=
          fun z => WIntegrand_comm C3 p' q' _ _ Zpos Zvel t'
        calc ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
            ≤ ∫⁻ z : PhasePoint, ENNReal.ofReal ((p ^ 3 * q)⁻¹) * H' t' z ∂μ0 :=
              lintegral_mono fun z => by gcongr; exact hH_le z
          _ = ENNReal.ofReal ((p ^ 3 * q)⁻¹) * ∫⁻ z : PhasePoint, H' t' z ∂μ0 :=
              lintegral_const_mul _ hH'_z
          _ ≤ ENNReal.ofReal ((p ^ 3 * q)⁻¹) *
                ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) := by
              gcongr; simp_rw [hcomm]; exact B.WIntegrand_mass_le ht' hC3 hp' hq' Zpos Zvel
          _ ≤ ENNReal.ofReal (M / (q * q') * ((p / q') ^ 3)⁻¹) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hM1 : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 ≤ M := le_max_left _ _
              have hrew : (p ^ 3 * q)⁻¹ * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) =
                  (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) * (1 / (q * q') * ((p / q') ^ 3)⁻¹) := by
                field_simp [ne_of_gt hp, ne_of_gt hq, ne_of_gt hq']
              rw [hrew]
              have : M / (q * q') * ((p / q') ^ 3)⁻¹ = M * (1 / (q * q') * ((p / q') ^ 3)⁻¹) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hM1 (by positivity)
      -- Bound C: two-time density bound.
      have hC : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (M / (q * q') * (d ^ 3)⁻¹) := by
        let h_ball : R3 → ℝ≥0∞ := fun y =>
          if ‖y - Zpos t'‖ ≤ C3 * p' then ENNReal.ofReal ((p' ^ 3 * q')⁻¹) else 0
        have hh_m : Measurable h_ball :=
          measurable_const.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
        have hle_ball : ∀ z, H' t' z ≤ h_ball (B.Ψ 0 t' z).1 := fun z => by
          dsimp only [H', WIntegrand, h_ball]
          split_ifs with h1 h2
          · exact le_rfl
          · exact False.elim (h2 h1.1)
          · exact zero_le
          · exact le_rfl
        have hint_ball : ∫⁻ y : R3, h_ball y = ENNReal.ofReal (unitBallVolumeR3 * C3 ^ 3 / q') := by
          have heq : h_ball =
              (Metric.closedBall (Zpos t') (C3 * p')).indicator (fun _ => ENNReal.ofReal ((p' ^ 3 * q')⁻¹)) := by
            ext y; by_cases hy : y ∈ Metric.closedBall (Zpos t') (C3 * p')
            · have hy' : ‖y - Zpos t'‖ ≤ C3 * p' := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
              simp [h_ball, Set.indicator_of_mem hy, hy']
            · have : ¬ ‖y - Zpos t'‖ ≤ C3 * p' := by
                simpa [Metric.mem_closedBall, dist_eq_norm] using hy
              simp [h_ball, Set.indicator_of_notMem hy, this]
          rw [heq, lintegral_indicator measurableSet_closedBall, setLIntegral_const,
            volume_closedBall_R3 (Zpos t') (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [ne_of_gt hp', ne_of_gt hq']
        calc ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
            ≤ ∫⁻ z : PhasePoint, H t z * h_ball (B.Ψ 0 t' z).1 ∂μ0 :=
              lintegral_mono fun z => by gcongr; exact hle_ball z
          _ ≤ ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * d ^ 3)) *
                ∫⁻ y : R3, h_ball y :=
              B.WIntegrand_two_time_le ht ht' hne hC3 hp hq Xpos Xvel hh_m
          _ = ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * d ^ 3)) *
                ENNReal.ofReal (unitBallVolumeR3 * C3 ^ 3 / q') := by rw [hint_ball]
          _ ≤ ENNReal.ofReal (M / (q * q') * (d ^ 3)⁻¹) := by
              rw [← ENNReal.ofReal_mul (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hM2 : B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6 ≤ M :=
                le_max_right _ _
              have hrew : B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * d ^ 3) *
                    (unitBallVolumeR3 * C3 ^ 3 / q') =
                  (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6) *
                    (1 / (q * q') * (d ^ 3)⁻¹) := by
                field_simp [ne_of_gt hq, ne_of_gt hq', ne_of_gt hd_pos]
              rw [hrew]
              have : M / (q * q') * (d ^ 3)⁻¹ = M * (1 / (q * q') * (d ^ 3)⁻¹) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hM2 (by positivity)
      -- Combine A, B, C: `min ≤ M / (q*q') * (max l d)⁻³ ≤ 64 * M / (q*q') * (l + r/K + d)⁻³`.
      have hmax_le : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (M / (q * q') * ((max l d) ^ 3)⁻¹) := by
        by_cases h1 : d ≤ l
        · rw [max_eq_left h1]
          by_cases h2 : p' / q ≤ p / q'
          · rw [show l = p / q' from max_eq_left h2]; exact hB
          · rw [show l = p' / q from max_eq_right (le_of_not_ge h2)]; exact hA
        · rw [max_eq_right (le_of_not_ge h1)]; exact hC
      refine hmax_le.trans (ENNReal.ofReal_le_ofReal ?_)
      have hld : (l + r / K) + d ≤ 4 * max l d := by
        have hrK : r / K ≤ l + d := (div_le_iff₀ hK_pos).mpr (by linarith)
        have h1 : l ≤ max l d := le_max_left l d
        have h2 : d ≤ max l d := le_max_right l d
        linarith
      have hcub : ((l + r / K) + d) ^ 3 ≤ 64 * (max l d) ^ 3 := by
        have h1 : ((l + r / K) + d) ^ 3 ≤ (4 * max l d) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hld 3
        linarith [show (4 * max l d) ^ 3 = 64 * (max l d) ^ 3 by ring]
      have hinv : ((max l d) ^ 3)⁻¹ ≤ 64 * (((l + r / K) + d) ^ 3)⁻¹ := by
        have hpos1 : 0 < (max l d) ^ 3 := by positivity
        have hpos2 : 0 < ((l + r / K) + d) ^ 3 := by positivity
        rw [inv_le_iff_one_le_mul₀ hpos1]
        have h1 : 1 = ((l + r / K) + d) ^ 3 * (((l + r / K) + d) ^ 3)⁻¹ :=
          (mul_inv_cancel₀ hpos2.ne').symm
        have h2 : ((l + r / K) + d) ^ 3 * (((l + r / K) + d) ^ 3)⁻¹ ≤
            (64 * (max l d) ^ 3) * (((l + r / K) + d) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right hcub (by positivity)
        linarith
      have hMqq : 0 ≤ M / (q * q') := by positivity
      calc M / (q * q') * ((max l d) ^ 3)⁻¹
          ≤ M / (q * q') * (64 * (((l + r / K) + d) ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv hMqq
        _ = 64 * M / (q * q') * (((l + r / K) + d) ^ 3)⁻¹ := by ring
  -- Integrate `t' ∈ J` for each `t ∈ J`, then compare with `BIntegrand lstar`.
  have houter : ∀ t ∈ J,
      ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
        ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * l)) *
          (ENNReal.ofReal (lstar / b) * BIntegrand lstar Xpos Zpos t) := by
    intro t htJ
    set r : ℝ := ‖Xpos t - Zpos t‖
    have hr_nn : 0 ≤ r := norm_nonneg _
    have hr_le : r ≤ Rmax := hXZ_bdd t htJ
    have hc_pos : 0 < l + r / K := by positivity
    have hae : ∀ᵐ t' ∂(volume.restrict J),
        ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (64 * M / (q * q')) *
            ENNReal.ofReal ((((l + r / K) + |t - t'|) ^ 3)⁻¹) := by
      have hne_ae : ∀ᵐ t' ∂(volume.restrict J), t' ≠ t :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem hJ_meas, hne_ae] with t' ht'J hne
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact hpair t htJ t' ht'J hne.symm
    have hint_t' :
        ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (64 * M / (q * q') * ((l + r / K) ^ 2)⁻¹) := by
      calc ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
          ≤ ∫⁻ t' in J, ENNReal.ofReal (64 * M / (q * q')) *
              ENNReal.ofReal ((((l + r / K) + |t - t'|) ^ 3)⁻¹) :=
            lintegral_mono_ae hae
        _ ≤ ∫⁻ t' : ℝ, ENNReal.ofReal (64 * M / (q * q')) *
              ENNReal.ofReal ((((l + r / K) + |t - t'|) ^ 3)⁻¹) :=
            setLIntegral_le_lintegral J _
        _ = ENNReal.ofReal (64 * M / (q * q')) *
              ∫⁻ t' : ℝ, ENNReal.ofReal ((((l + r / K) + |t - t'|) ^ 3)⁻¹) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (64 * M / (q * q')) * ENNReal.ofReal (((l + r / K) ^ 2)⁻¹) := by
            gcongr; exact lintegral_inv_add_abs_pow_three_le hc_pos t
        _ = ENNReal.ofReal (64 * M / (q * q') * ((l + r / K) ^ 2)⁻¹) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    refine hint_t'.trans ?_
    dsimp only [BIntegrand]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
      unfold C_WW
      have hM_nn : 0 ≤ M := hM_pos.le
      have hmax_nn : 0 ≤ max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) :=
        le_trans (by positivity) (le_max_left _ _)
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    -- Key algebraic comparison: `((l + r/K)^2)⁻¹ ≤ K^2 * max (...) * (lstar / l) * ((lstar + r)^2)⁻¹`.
    have hcomp : ((l + r / K) ^ 2)⁻¹ ≤
        K ^ 2 * max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) *
          (lstar / l) * ((lstar + r) ^ 2)⁻¹ := by
      have hlKr : l + r / K = (K * l + r) / K := by field_simp [ne_of_gt hK_pos]
      rw [hlKr, div_pow, inv_div]
      by_cases hl1 : l ≤ 1
      · have hls : lstar = l := min_eq_right hl1
        rw [hls, div_self (ne_of_gt hl_pos), mul_one]
        have hmin_pos : 0 < min K 1 := lt_min hK_pos zero_lt_one
        have hKL : min K 1 * (l + r) ≤ K * l + r := by
          have h1 : min K 1 ≤ K := min_le_left K 1
          have h2 : min K 1 ≤ 1 := min_le_right K 1
          nlinarith
        have hsq : (min K 1) ^ 2 * (l + r) ^ 2 ≤ (K * l + r) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hKL 2
        have hinv_le : ((K * l + r) ^ 2)⁻¹ ≤ (min K 1)⁻¹ ^ 2 * ((l + r) ^ 2)⁻¹ := by
          rw [inv_pow, ← mul_inv]
          exact inv_anti₀ (by positivity) hsq
        have hle_max : (min K 1)⁻¹ ^ 2 ≤ max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) :=
          le_max_left _ _
        calc K ^ 2 / (K * l + r) ^ 2
            = K ^ 2 * ((K * l + r) ^ 2)⁻¹ := by ring
          _ ≤ K ^ 2 * ((min K 1)⁻¹ ^ 2 * ((l + r) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ ≤ K ^ 2 * (max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) * ((l + r) ^ 2)⁻¹) := by
              gcongr
          _ = K ^ 2 * max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) * ((l + r) ^ 2)⁻¹ := by ring
      · have hl_gt : 1 < l := lt_of_not_ge hl1
        have hls : lstar = 1 := min_eq_left hl_gt.le
        rw [hls]
        have h1 : (K * l) ^ 2 ≤ (K * l + r) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h2 : (1 + r) ^ 2 ≤ (1 + Rmax) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h3 : (1 + r) ^ 2 ≤ l * (1 + Rmax) ^ 2 := by nlinarith
        have hinv_le : K ^ 2 / (K * l + r) ^ 2 ≤
            K ^ 2 * ((1 + Rmax) ^ 2 / K ^ 2) * (1 / l) * ((1 + r) ^ 2)⁻¹ := by
          have hpos_den : 0 < (K * l + r) ^ 2 := by positivity
          have hpos_1r : 0 < (1 + r) ^ 2 := by positivity
          have hsimpl : K ^ 2 * ((1 + Rmax) ^ 2 / K ^ 2) * (1 / l) * ((1 + r) ^ 2)⁻¹ =
              (1 + Rmax) ^ 2 / (l * (1 + r) ^ 2) := by
            field_simp [ne_of_gt hK_pos, ne_of_gt hl_pos, ne_of_gt hpos_1r]
          rw [hsimpl, div_le_div_iff₀ hpos_den (by positivity)]
          have : K ^ 2 * (l * (1 + r) ^ 2) ≤ (K * l) ^ 2 * (1 + Rmax) ^ 2 := by
            have : K ^ 2 * (l * (1 + r) ^ 2) ≤ K ^ 2 * (l * (l * (1 + Rmax) ^ 2)) := by
              have : (1 + r) ^ 2 ≤ l * (1 + Rmax) ^ 2 := h3
              nlinarith [sq_nonneg K]
            nlinarith [show (K * l) ^ 2 * (1 + Rmax) ^ 2 = K ^ 2 * (l * (l * (1 + Rmax) ^ 2)) by ring]
          nlinarith
        have hle_max : (1 + Rmax) ^ 2 / K ^ 2 ≤ max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) :=
          le_max_right _ _
        refine hinv_le.trans ?_
        gcongr
    have hcoeff :
        B.C_WW C3 L Rmax * b / (q * q' * l) * (lstar / b * ((lstar + r) ^ 2)⁻¹) =
          64 * M / (q * q') * (K ^ 2 * max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) *
            (lstar / l) * ((lstar + r) ^ 2)⁻¹) := by
      dsimp only [C_WW, M, K]
      field_simp [ne_of_gt hb, ne_of_gt hq, ne_of_gt hq', ne_of_gt hl_pos]
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left hcomp (by positivity)
  calc ∫⁻ t in J, ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
      ≤ ∫⁻ t in J, ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * l)) *
          (ENNReal.ofReal (lstar / b) * BIntegrand lstar Xpos Zpos t) :=
        setLIntegral_mono' hJ_meas houter
    _ = ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * l)) *
          (ENNReal.ofReal (lstar / b) * ∫⁻ t in J, BIntegrand lstar Xpos Zpos t) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
    _ = ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * l)) * BTest J b lstar Xpos Zpos := rfl

/-- Constant for the mixed `B * W` bound in Lemma `l:two`. -/
noncomputable def C_mixed (C3 Rmax : ℝ) : ℝ :=
  Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) * (1 + Rmax) ^ 2

/-- **Lemma `l:two` (mixed bound)**:
`E_Y[B_λ(X, Y) * W_{p',q'}(Y, Z)] ≤ C_mixed * B_1(X, Z)`. -/
theorem lemma_2_2_mixed {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b lam p' q' Rmax : ℝ}
    (hC3 : 0 < C3) (hb : 0 < b) (hlam : 0 < lam) (hp' : 0 < p') (hq' : 0 < q') (hq'1 : q' ≤ 1)
    (hRmax : 0 ≤ Rmax)
    {Xpos Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax) :
    ∫⁻ z : PhasePoint,
        BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) *
          WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
            ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.C_mixed C3 Rmax) * BTest J b 1 Xpos Zpos := by
  let μ0 : Measure PhasePoint := phaseDensity (B.f 0)
  have : SFinite μ0 := sFinite_phaseDensity (B.f 0)
  let Wf : PhasePoint → ℝ≥0∞ := fun z =>
    WTest J C3 p' q' Zpos Zvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
  let Bf : PhasePoint → ℝ≥0∞ := fun z =>
    BTest J b lam (fun s => (B.Ψ 0 s z).1) Xpos
  have hWf_meas : Measurable Wf := by
    have hH_joint : Measurable (fun p0 : PhasePoint × ℝ =>
        WIntegrand C3 p' q' Zpos Zvel (fun s => (B.Ψ 0 s p0.1).1) (fun s => (B.Ψ 0 s p0.1).2) p0.2) := by
      have hpos_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).1) :=
        measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
      have hvel_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).2) :=
        measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
      have hset : MeasurableSet {p0 : PhasePoint × ℝ |
          ‖Zpos p0.2 - (B.Ψ 0 p0.2 p0.1).1‖ ≤ C3 * p' ∧ ‖Zvel p0.2 - (B.Ψ 0 p0.2 p0.1).2‖ ≤ C3 * q'} :=
        (measurableSet_le ((hZpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
          (measurableSet_le ((hZvel.comp measurable_snd).sub hvel_m).norm measurable_const)
      exact measurable_const.ite hset measurable_const
    exact hH_joint.lintegral_prod_right'
  have hBf_meas : Measurable Bf := by
    have hG_joint : Measurable (fun p0 : PhasePoint × ℝ =>
        BIntegrand lam (fun s => (B.Ψ 0 s p0.1).1) Xpos p0.2) := by
      have hpos_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).1) :=
        measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
      exact ENNReal.measurable_ofReal.comp
        (((measurable_const.add (hpos_m.sub (hXpos.comp measurable_snd)).norm).pow_const 2).inv)
    exact measurable_const.mul hG_joint.lintegral_prod_right'
  -- Symmetry: `B(X, Y) * W(Y, Z) = Bf z * Wf z`.
  have hsym : ∀ z : PhasePoint,
      BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) *
        WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel =
      (Bf z * (Wf z) ^ (1 / 2 : ℝ)) * (Wf z) ^ (1 / 2 : ℝ) := fun z => by
    rw [BTest_comm, WTest_comm, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num; rfl
  simp_rw [hsym]
  -- Cauchy-Schwarz in `z`.
  have hpq : Real.HolderConjugate (2 : ℝ) 2 := by constructor <;> norm_num
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ0 hpq
    (f := fun z => Bf z * (Wf z) ^ (1 / 2 : ℝ))
    (g := fun z => (Wf z) ^ (1 / 2 : ℝ))
    (hBf_meas.mul (hWf_meas.pow_const (1 / 2 : ℝ))).aemeasurable
    (hWf_meas.pow_const (1 / 2 : ℝ)).aemeasurable
  have hL1 : ∀ z, (Bf z * (Wf z) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = Wf z * (Bf z) ^ 2 := fun z => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num; rw [mul_comm]
  have hL2 : ∀ z, ((Wf z) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = Wf z := fun z => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [hL1, hL2] at hCS
  have hWB2 := B.lemma_2_2_WB2 hJ_meas hJ_sub hC3 hb hlam hp' hq' hZpos hZvel hXpos
  have hW1 := B.lemma_2_2_Wone hJ_meas hJ_sub hC3 hp' hq' hZpos hZvel
  have hprod_le :
      (∫⁻ z : PhasePoint, Wf z * (Bf z) ^ 2 ∂μ0) ^ (1 / 2 : ℝ) *
        (∫⁻ z : PhasePoint, Wf z ∂μ0) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
        volume J := by
    have h1 := ENNReal.rpow_le_rpow hWB2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := ENNReal.rpow_le_rpow hW1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine (mul_le_mul' h1 h2).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hvol : (volume J) ^ (1 / 2 : ℝ) * (volume J) ^ (1 / 2 : ℝ) = volume J := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    calc (ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) ^ (1 / 2 : ℝ) * (volume J) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) ^ (1 / 2 : ℝ) *
            (volume J) ^ (1 / 2 : ℝ))
        = (ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) ^ (1 / 2 : ℝ)) *
            ((volume J) ^ (1 / 2 : ℝ) * (volume J) ^ (1 / 2 : ℝ)) := by ring
      _ = (ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) ^ (1 / 2 : ℝ)) *
            volume J := by rw [hvol]
      _ ≤ ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
            volume J := by
          gcongr
          rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (B.C_WB2_nonneg hC3) (by positivity)) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by have := B.hCf; have := unitBallVolumeR3_pos; positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by have := B.C_WB2_nonneg hC3; positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            ← Real.sqrt_mul (div_nonneg (B.C_WB2_nonneg hC3) (by positivity))]
          have hq'2 : q' ^ 2 ≤ 1 := by nlinarith
          have hle_in : B.C_WB2 C3 / b ^ 2 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) ≤
              B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) / b ^ 2 := by
            have hnn : 0 ≤ B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) / b ^ 2 :=
              div_nonneg (mul_nonneg (B.C_WB2_nonneg hC3)
                (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)) (by positivity)
            have heq : B.C_WB2 C3 / b ^ 2 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) =
                (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) / b ^ 2) * q' ^ 2 := by ring
            rw [heq]; nlinarith
          calc Real.sqrt (B.C_WB2 C3 / b ^ 2 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2))
              ≤ Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) / b ^ 2) :=
                Real.sqrt_le_sqrt hle_in
            _ = Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b := by
                rw [Real.sqrt_div (mul_nonneg (B.C_WB2_nonneg hC3)
                  (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)),
                  Real.sqrt_sq hb.le]
  -- Lower bound `BTest J b 1 Xpos Zpos` by `(1 / (b * (1 + Rmax)²)) * volume J`.
  have hB1_lb : volume J ≤
      ENNReal.ofReal ((1 + Rmax) ^ 2) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t := by
    calc volume J
        = ∫⁻ _ in J, (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ t in J, ENNReal.ofReal ((1 + Rmax) ^ 2) * BIntegrand 1 Xpos Zpos t := by
          refine setLIntegral_mono' hJ_meas fun t htJ => ?_
          dsimp only [BIntegrand]
          rw [← ENNReal.ofReal_mul (by positivity)]
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
          apply ENNReal.ofReal_le_ofReal
          have h1 : (1 + ‖Xpos t - Zpos t‖) ^ 2 ≤ (1 + Rmax) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith [hXZ_bdd t htJ]) 2
          rw [← div_eq_mul_inv, one_le_div (by positivity)]
          exact h1
      _ = ENNReal.ofReal ((1 + Rmax) ^ 2) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (((measurable_const.add (hXpos.sub hZpos).norm).pow_const 2).inv))
  refine hCS.trans (hprod_le.trans ?_)
  unfold BTest C_mixed
  calc ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
          volume J
      ≤ ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
          (ENNReal.ofReal ((1 + Rmax) ^ 2) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t) := by
        gcongr
    _ = ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) *
          (1 + Rmax) ^ 2) *
          (ENNReal.ofReal (1 / b) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t) := by
        have hconst :
            ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
              ENNReal.ofReal ((1 + Rmax) ^ 2) =
            ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) *
              (1 + Rmax) ^ 2) * ENNReal.ofReal (1 / b) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [← mul_assoc, hconst, mul_assoc]

/-! ### Part 3: Lemma `l:path` (iterated path integral bound, `eq:path`) -/

/-- Position bound on `[-Tbar, T]` for characteristics starting in `support (B.f 0)`:
`‖(B.Ψ 0 s z).1‖ ≤ 2 * B.C0 + B.Emax`. -/
lemma flow_pos_norm_le_on_support {z : PhasePoint} (hz : B.f 0 z ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (-B.Tbar) B.T) :
    ‖(B.Ψ 0 s z).1‖ ≤ 2 * B.C0 + B.Emax := by
  have hz_supp := B.hf_support 0 ⟨le_rfl, B.hT.le⟩ z hz
  have hx0 : ‖z.1‖ ≤ B.C0 := by linarith [norm_nonneg z.2]
  have h0_mem : (0 : ℝ) ∈ Icc (-B.Tbar) B.T := ⟨by linarith [B.hTbar], B.hT.le⟩
  have hlip := B.flow_pos_lipschitz_on_support hz hs h0_mem
  rw [B.hΨ_self 0 z, sub_zero] at hlip
  have habs : |s| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [hs.1, B.hTbar_le, B.hT_le_one], hs.2.trans B.hT_le_one⟩
  have htri : ‖(B.Ψ 0 s z).1‖ ≤ ‖z.1‖ + ‖(B.Ψ 0 s z).1 - z.1‖ := by
    have h := norm_add_le z.1 ((B.Ψ 0 s z).1 - z.1)
    have heq : z.1 + ((B.Ψ 0 s z).1 - z.1) = (B.Ψ 0 s z).1 := by abel
    rwa [heq] at h
  have hCE : 0 ≤ B.C0 + B.Emax := by linarith [B.hC0, B.hEmax]
  nlinarith

/-- Iterated expectation `E_{Z_1, ..., Z_k}[∏_{j=1}^{k+1} W_{p_j, q_j}(Z_{j-1}, Z_j)]`
along a path of `d = k + 1` encounter tests from `(Xpos, Xvel)` to `(Zpos, Zvel)`
with `k` independent intermediate characteristics distributed according to `phaseDensity (B.f 0)`. -/
noncomputable def pathExpectation (J : Set ℝ) (C3 : ℝ)
    (Xpos Xvel Zpos Zvel : ℝ → R3) :
    ∀ (k : ℕ), (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → ℝ≥0∞
  | 0, p, q => WTest J C3 (p 0) (q 0) Xpos Xvel Zpos Zvel
  | k + 1, p, q =>
      ∫⁻ z : PhasePoint,
        pathExpectation J C3 Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
          k (fun i => p i.castSucc) (fun i => q i.castSucc) *
        WTest J C3 (p (Fin.last (k + 1))) (q (Fin.last (k + 1)))
          (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
        ∂(phaseDensity (B.f 0))

/-- Helper: `lintegral` with respect to `phaseDensity (B.f 0)` only sees points with `B.f 0 z ≠ 0`. -/
private lemma lintegral_phaseDensity_mono_on_support {f g : PhasePoint → ℝ≥0∞}
    (h : ∀ z : PhasePoint, B.f 0 z ≠ 0 → f z ≤ g z) :
    ∫⁻ z : PhasePoint, f z ∂(phaseDensity (B.f 0)) ≤
      ∫⁻ z : PhasePoint, g z ∂(phaseDensity (B.f 0)) := by
  refine lintegral_mono_ae ?_
  unfold phaseDensity
  rw [ae_withDensity_iff (B.hf_meas 0).ennreal_ofReal]
  refine Filter.Eventually.of_forall fun z hnz => h z ?_
  intro hf0; apply hnz; simp [hf0]

/-- Path constant `C_path` for `k ≥ 1` intermediate vertices (`d = k + 1 ≥ 2`). -/
noncomputable def C_path (C3 L R0 : ℝ) (k : ℕ) : ℝ :=
  let Lmax : ℝ := max L (B.C0 + B.Emax)
  let Rmax : ℝ := 2 * R0 + 2 * B.C0 + B.Emax
  B.C_WW C3 Lmax Rmax * (B.C_mixed C3 Rmax) ^ (k - 1)

lemma C_WW_nonneg {C3 L Rmax : ℝ} (hC3 : 0 < C3) : 0 ≤ B.C_WW C3 L Rmax := by
  unfold C_WW
  have h1 : 0 ≤ B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 := by
    have := B.hCf; have := unitBallVolumeR3_pos; positivity
  have hM : 0 ≤ max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
      (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6) :=
    le_trans h1 (le_max_left _ _)
  have hK : 0 ≤ max (2 * C3) (B.C0 + B.Emax + L) := le_trans (by positivity) (le_max_left _ _)
  have hmax : 0 ≤ max ((min (max (2 * C3) (B.C0 + B.Emax + L)) 1)⁻¹ ^ 2)
      ((1 + Rmax) ^ 2 / (max (2 * C3) (B.C0 + B.Emax + L)) ^ 2) :=
    le_trans (by positivity) (le_max_left _ _)
  positivity

lemma C_mixed_nonneg {C3 Rmax : ℝ} : 0 ≤ B.C_mixed C3 Rmax := by
  unfold C_mixed; positivity

/-- **Lemma `l:path` (case `d = 2`, i.e., `k = 1`)**:
`pathExpectation ... 1 p q ≤ C_WW * B_{l_*}(X, Z)` with `l_* ∈ [b, 1]`. -/
lemma lemma_2_3_path_two {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b L Rmax : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hRmax : 0 ≤ Rmax)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax)
    {p q : Fin 2 → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i) :
    ∃ lam : ℝ, lam ∈ Icc b 1 ∧
      B.pathExpectation J C3 Xpos Xvel Zpos Zvel 1 p q ≤
        ENNReal.ofReal (B.C_WW C3 L Rmax) * BTest J b lam Xpos Zpos := by
  let l : ℝ := max (p 0 / q 1) (p 1 / q 0)
  have hl_ge_ratio : p 0 / q 1 ≤ l := le_max_left _ _
  have hl_ge_b : b ≤ l := by
    have h1 : b / (q 0 * q 1) ≤ p 0 / q 1 := by
      rw [div_le_div_iff₀ (mul_pos (hq 0) (hq 1)) (hq 1)]
      have := hpq 0
      nlinarith [hq 1]
    have h2 : b ≤ b / (q 0 * q 1) := by
      rw [le_div_iff₀ (mul_pos (hq 0) (hq 1))]
      have hq01 : q 0 * q 1 ≤ 1 := by nlinarith [hq 0, hq1 0, hq 1, hq1 1]
      nlinarith
    exact (h2.trans h1).trans hl_ge_ratio
  have hcoeff_le : B.C_WW C3 L Rmax * b / (q 0 * q 1 * l) ≤ B.C_WW C3 L Rmax := by
    have hden_ge : b ≤ q 0 * q 1 * l := by
      have h1 : p 0 * q 0 = q 0 * q 1 * (p 0 / q 1) := by field_simp [ne_of_gt (hq 1)]
      have h2 : q 0 * q 1 * (p 0 / q 1) ≤ q 0 * q 1 * l :=
        mul_le_mul_of_nonneg_left hl_ge_ratio (mul_nonneg (hq 0).le (hq 1).le)
      linarith [hpq 0]
    have hden_pos : 0 < q 0 * q 1 * l := lt_of_lt_of_le hb hden_ge
    rw [div_le_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hden_ge (B.C_WW_nonneg hC3)
  refine ⟨min 1 l, ⟨le_min hb1 hl_ge_b, min_le_left 1 l⟩, ?_⟩
  have hWW := B.lemma_2_2_WW hJ_meas hJ_sub hC3 hb (hp 0) (hq 0) (hq1 0) (hp 1) (hq 1) (hq1 1)
    hl_ge_b hL hRmax hXpos hXvel hZpos hZvel hZ_lip hXZ_bdd
  have hrew : B.pathExpectation J C3 Xpos Xvel Zpos Zvel 1 p q =
      ∫⁻ z : PhasePoint,
        WTest J C3 (p 0) (q 0) Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          WTest J C3 (p 1) (q 1) (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
            ∂(phaseDensity (B.f 0)) := rfl
  rw [hrew]
  refine hWW.trans ?_
  gcongr

/-- **Lemma `l:path` (case `d ≥ 3`, i.e., `k ≥ 2`)**:
integrating out `Z_1, ..., Z_k` produces `≤ C_path * B_1(X, Z)` (even when `Z = X`). -/
theorem lemma_2_3_path_B1 {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b L R0 : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (_hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0)
    {Xpos Xvel : ℝ → R3} (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) :
    ∀ (m : ℕ) {Zpos Zvel : ℝ → R3},
      Measurable Zpos → Measurable Zvel →
      (∀ t ∈ J, ‖Zpos t‖ ≤ R0 + 2 * B.C0 + B.Emax) →
      ∀ {p q : Fin (m + 3) → ℝ},
        (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, q i ≤ 1) → (∀ i, b ≤ p i * q i) →
        B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 2) p q ≤
          ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) * BTest J b 1 Xpos Zpos := by
  intro m
  induction m with
  | zero =>
    intro Zpos Zvel hZpos hZvel hZ_bdd p q hp hq hq1 hpq
    let Lmax : ℝ := max L (B.C0 + B.Emax)
    let Rmax : ℝ := 2 * R0 + 2 * B.C0 + B.Emax
    have hLmax : 0 ≤ Lmax := le_trans hL (le_max_left _ _)
    have hRmax : 0 ≤ Rmax := by linarith [B.hC0, B.hEmax]
    -- Fix `lam ∈ [b, 1]` from the first two scales `(p 0, q 0)` and `(p 1, q 1)`.
    let l : ℝ := max (p 0 / q 1) (p 1 / q 0)
    let lam : ℝ := min 1 l
    have hlam_pos : 0 < lam := by
      have hl_ge : b ≤ l := by
        have h1 : b / (q 0 * q 1) ≤ p 0 / q 1 := by
          rw [div_le_div_iff₀ (mul_pos (hq 0) (hq 1)) (hq 1)]
          nlinarith [hpq 0, hq 1]
        have h2 : b ≤ b / (q 0 * q 1) := by
          rw [le_div_iff₀ (mul_pos (hq 0) (hq 1))]
          have : q 0 * q 1 ≤ 1 := by nlinarith [hq 0, hq1 0, hq 1, hq1 1]
          nlinarith
        exact (h2.trans h1).trans (le_max_left _ _)
      exact lt_min zero_lt_one (lt_of_lt_of_le hb hl_ge)
    -- Step 1: bound the inner `pathExpectation ... 1` for every `z ∈ support (B.f 0)`.
    have hinner : ∀ z : PhasePoint, B.f 0 z ≠ 0 →
        B.pathExpectation J C3 Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
          1 (fun i => p i.castSucc) (fun i => q i.castSucc) ≤
          ENNReal.ofReal (B.C_WW C3 Lmax Rmax) * BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) := by
      intro z hfz
      have hz_pos_m : Measurable (fun s => (B.Ψ 0 s z).1) :=
        measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_id.prodMk (measurable_const (a := z))))
      have hz_vel_m : Measurable (fun s => (B.Ψ 0 s z).2) :=
        measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_id.prodMk (measurable_const (a := z))))
      have hz_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖(B.Ψ 0 t' z).1 - (B.Ψ 0 t z).1‖ ≤ Lmax * |t - t'| := by
        intro t htJ t' ht'J
        have h1 := B.flow_pos_lipschitz_on_support hfz (hJ_sub ht'J) (hJ_sub htJ)
        rw [abs_sub_comm t' t] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right L _) (abs_nonneg _))
      have hz_bdd : ∀ t ∈ J, ‖Xpos t - (B.Ψ 0 t z).1‖ ≤ Rmax := by
        intro t htJ
        have h1 := norm_sub_le (Xpos t) (B.Ψ 0 t z).1
        have h2 := hX_bdd t htJ
        have h3 := B.flow_pos_norm_le_on_support hfz (hJ_sub htJ)
        dsimp only [Rmax]; linarith
      have hl_ge_ratio : p 0 / q 1 ≤ l := le_max_left _ _
      have hl_ge_b : b ≤ l := by
        have h1 : b / (q 0 * q 1) ≤ p 0 / q 1 := by
          rw [div_le_div_iff₀ (mul_pos (hq 0) (hq 1)) (hq 1)]
          nlinarith [hpq 0, hq 1]
        have h2 : b ≤ b / (q 0 * q 1) := by
          rw [le_div_iff₀ (mul_pos (hq 0) (hq 1))]
          have : q 0 * q 1 ≤ 1 := by nlinarith [hq 0, hq1 0, hq 1, hq1 1]
          nlinarith
        exact (h2.trans h1).trans hl_ge_ratio
      have hcoeff_le : B.C_WW C3 Lmax Rmax * b / (q 0 * q 1 * l) ≤ B.C_WW C3 Lmax Rmax := by
        have hden_ge : b ≤ q 0 * q 1 * l := by
          have h1 : p 0 * q 0 = q 0 * q 1 * (p 0 / q 1) := by field_simp [ne_of_gt (hq 1)]
          have h2 : q 0 * q 1 * (p 0 / q 1) ≤ q 0 * q 1 * l :=
            mul_le_mul_of_nonneg_left hl_ge_ratio (mul_nonneg (hq 0).le (hq 1).le)
          linarith [hpq 0]
        rw [div_le_iff₀ (lt_of_lt_of_le hb hden_ge)]
        exact mul_le_mul_of_nonneg_left hden_ge (B.C_WW_nonneg hC3)
      have hWW := B.lemma_2_2_WW hJ_meas hJ_sub hC3 hb (hp 0) (hq 0) (hq1 0) (hp 1) (hq 1) (hq1 1)
        hl_ge_b hLmax hRmax hXpos hXvel hz_pos_m hz_vel_m hz_lip hz_bdd
      have hrew : B.pathExpectation J C3 Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
            1 (fun i => p i.castSucc) (fun i => q i.castSucc) =
          ∫⁻ w : PhasePoint,
            WTest J C3 (p 0) (q 0) Xpos Xvel (fun s => (B.Ψ 0 s w).1) (fun s => (B.Ψ 0 s w).2) *
              WTest J C3 (p 1) (q 1) (fun s => (B.Ψ 0 s w).1) (fun s => (B.Ψ 0 s w).2)
                (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) ∂(phaseDensity (B.f 0)) := rfl
      rw [hrew]
      exact hWW.trans (by gcongr)
    -- Step 2: integrate out `z` via `lemma_2_2_mixed`.
    have hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax := fun t htJ => by
      have := norm_sub_le (Xpos t) (Zpos t)
      have := hX_bdd t htJ
      have := hZ_bdd t htJ
      dsimp only [Rmax]; linarith
    have hstep1 :
        B.pathExpectation J C3 Xpos Xvel Zpos Zvel 2 p q ≤
          ENNReal.ofReal (B.C_WW C3 Lmax Rmax) *
            ∫⁻ z : PhasePoint,
              BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) *
                WTest J C3 (p (Fin.last 2)) (q (Fin.last 2))
                  (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
                    ∂(phaseDensity (B.f 0)) := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine B.lintegral_phaseDensity_mono_on_support fun z hfz => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hinner z hfz) zero_le
    refine hstep1.trans ?_
    have hmix := B.lemma_2_2_mixed hJ_meas hJ_sub hC3 hb hlam_pos
      (hp (Fin.last 2)) (hq (Fin.last 2)) (hq1 (Fin.last 2)) hRmax hXpos hZpos hZvel hXZ_bdd
    calc ENNReal.ofReal (B.C_WW C3 Lmax Rmax) *
            ∫⁻ z : PhasePoint,
              BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) *
                WTest J C3 (p (Fin.last 2)) (q (Fin.last 2))
                  (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
                    ∂(phaseDensity (B.f 0))
        ≤ ENNReal.ofReal (B.C_WW C3 Lmax Rmax) *
            (ENNReal.ofReal (B.C_mixed C3 Rmax) * BTest J b 1 Xpos Zpos) := by gcongr
      _ = ENNReal.ofReal (B.C_path C3 L R0 2) * BTest J b 1 Xpos Zpos := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (B.C_WW_nonneg hC3)]
          congr 2; dsimp only [C_path, Lmax, Rmax]; ring
  | succ m ih =>
    intro Zpos Zvel hZpos hZvel hZ_bdd p q hp hq hq1 hpq
    let Lmax : ℝ := max L (B.C0 + B.Emax)
    let Rmax : ℝ := 2 * R0 + 2 * B.C0 + B.Emax
    have hRmax : 0 ≤ Rmax := by linarith [B.hC0, B.hEmax]
    have hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax := fun t htJ => by
      have := norm_sub_le (Xpos t) (Zpos t)
      have := hX_bdd t htJ
      have := hZ_bdd t htJ
      dsimp only [Rmax]; linarith
    have hstep1 :
        B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 3) p q ≤
          ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) *
            ∫⁻ z : PhasePoint,
              BTest J b 1 Xpos (fun s => (B.Ψ 0 s z).1) *
                WTest J C3 (p (Fin.last (m + 3))) (q (Fin.last (m + 3)))
                  (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
                    ∂(phaseDensity (B.f 0)) := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine B.lintegral_phaseDensity_mono_on_support fun z hfz => ?_
      have hz_pos_m : Measurable (fun s => (B.Ψ 0 s z).1) :=
        measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_id.prodMk (measurable_const (a := z))))
      have hz_vel_m : Measurable (fun s => (B.Ψ 0 s z).2) :=
        measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_id.prodMk (measurable_const (a := z))))
      have hz_bdd : ∀ t ∈ J, ‖(B.Ψ 0 t z).1‖ ≤ R0 + 2 * B.C0 + B.Emax := fun t htJ => by
        linarith [B.flow_pos_norm_le_on_support hfz (hJ_sub htJ)]
      have hih := ih hz_pos_m hz_vel_m hz_bdd
        (fun i => hp i.castSucc) (fun i => hq i.castSucc)
        (fun i => hq1 i.castSucc) (fun i => hpq i.castSucc)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hih zero_le
    refine hstep1.trans ?_
    have hmix := B.lemma_2_2_mixed hJ_meas hJ_sub hC3 hb zero_lt_one
      (hp (Fin.last (m + 3))) (hq (Fin.last (m + 3))) (hq1 (Fin.last (m + 3)))
      hRmax hXpos hZpos hZvel hXZ_bdd
    calc ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) *
            ∫⁻ z : PhasePoint,
              BTest J b 1 Xpos (fun s => (B.Ψ 0 s z).1) *
                WTest J C3 (p (Fin.last (m + 3))) (q (Fin.last (m + 3)))
                  (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
                    ∂(phaseDensity (B.f 0))
        ≤ ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) *
            (ENNReal.ofReal (B.C_mixed C3 Rmax) * BTest J b 1 Xpos Zpos) := by gcongr
      _ = ENNReal.ofReal (B.C_path C3 L R0 (m + 3)) * BTest J b 1 Xpos Zpos := by
          have hCnn : 0 ≤ B.C_path C3 L R0 (m + 2) := by
            unfold C_path
            exact mul_nonneg (B.C_WW_nonneg hC3) (pow_nonneg B.C_mixed_nonneg _)
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCnn]
          congr 2; dsimp only [C_path, Lmax, Rmax]
          rw [show m + 3 - 1 = (m + 2 - 1) + 1 by omega, pow_succ]; ring

/-- **Lemma `l:path` (`eq:path`)**: for any `d = k + 1 ≥ 2` (`k ≥ 1`) with `p_j q_j ≥ b`,
`pathExpectation ... k p q ≤ C_path * ⨆ lam ∈ Icc b 1, BTest J b lam Xpos Zpos`. -/
theorem lemma_2_3_path {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b L R0 : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) (hZ_bdd : ∀ t ∈ J, ‖Zpos t‖ ≤ R0)
    {k : ℕ} (hk : 1 ≤ k) {p q : Fin (k + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i) :
    B.pathExpectation J C3 Xpos Xvel Zpos Zvel k p q ≤
      ENNReal.ofReal (B.C_path C3 L R0 k) *
        ⨆ (lam : ℝ) (_ : lam ∈ Icc b 1), BTest J b lam Xpos Zpos := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      let Lmax : ℝ := max L (B.C0 + B.Emax)
      let Rmax : ℝ := 2 * R0 + 2 * B.C0 + B.Emax
      have hLmax : 0 ≤ Lmax := le_trans hL (le_max_left _ _)
      have hRmax : 0 ≤ Rmax := by linarith [B.hC0, B.hEmax]
      have hZ_lip' : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ Lmax * |t - t'| :=
        fun t htJ t' ht'J => (hZ_lip t htJ t' ht'J).trans
          (mul_le_mul_of_nonneg_right (le_max_left L _) (abs_nonneg _))
      have hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax := fun t htJ => by
        have := norm_sub_le (Xpos t) (Zpos t)
        have := hX_bdd t htJ; have := hZ_bdd t htJ
        dsimp only [Rmax]; linarith [B.hC0, B.hEmax]
      obtain ⟨lam, hlam_mem, hle⟩ := B.lemma_2_3_path_two hJ_meas hJ_sub hC3 hb hb1 hLmax hRmax
        hXpos hXvel hZpos hZvel hZ_lip' hXZ_bdd hp hq hq1 hpq
      refine hle.trans ?_
      have hCeq : B.C_path C3 L R0 1 = B.C_WW C3 Lmax Rmax := by
        dsimp only [C_path, Lmax, Rmax]; simp
      rw [hCeq]
      gcongr
      exact le_biSup (fun lam => BTest J b lam Xpos Zpos) hlam_mem
    | succ m =>
      have hZ_bdd' : ∀ t ∈ J, ‖Zpos t‖ ≤ R0 + 2 * B.C0 + B.Emax := fun t htJ => by
        linarith [hZ_bdd t htJ, B.hC0, B.hEmax]
      have hle := B.lemma_2_3_path_B1 hJ_meas hJ_sub hC3 hb hb1 hL hR0 hXpos hXvel hX_bdd
        m hZpos hZvel hZ_bdd' hp hq hq1 hpq
      refine hle.trans ?_
      gcongr
      exact le_biSup (fun lam => BTest J b lam Xpos Zpos) ⟨hb1, le_rfl⟩

/-- **Lemma `l:path` (second assertion, `d ≥ 3`)**: for `d = k + 1 ≥ 3` (`k ≥ 2`), the path
expectation is bounded by `2 * C_path / b`, even when `Z = X`. -/
theorem lemma_2_3_path_ge_three {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b L R0 : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) (hZ_bdd : ∀ t ∈ J, ‖Zpos t‖ ≤ R0)
    {m : ℕ} {p q : Fin (m + 3) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i) :
    B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 2) p q ≤
      ENNReal.ofReal (2 * B.C_path C3 L R0 (m + 2) / b) := by
  have hZ_bdd' : ∀ t ∈ J, ‖Zpos t‖ ≤ R0 + 2 * B.C0 + B.Emax := fun t htJ => by
    linarith [hZ_bdd t htJ, B.hC0, B.hEmax]
  have hle := B.lemma_2_3_path_B1 hJ_meas hJ_sub hC3 hb hb1 hL hR0 hXpos hXvel hX_bdd
    m hZpos hZvel hZ_bdd' hp hq hq1 hpq
  have hB1_le : BTest J b 1 Xpos Zpos ≤ ENNReal.ofReal (2 / b) := by
    unfold BTest
    have hint_le : ∫⁻ t in J, BIntegrand 1 Xpos Zpos t ≤ volume J := by
      calc ∫⁻ t in J, BIntegrand 1 Xpos Zpos t
          ≤ ∫⁻ _ in J, (1 : ℝ≥0∞) := by
            refine setLIntegral_mono' hJ_meas fun t _ => ?_
            dsimp only [BIntegrand]
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
            apply ENNReal.ofReal_le_ofReal
            have h1 : (1 : ℝ) ≤ (1 + ‖Xpos t - Zpos t‖) ^ 2 := by
              nlinarith [norm_nonneg (Xpos t - Zpos t)]
            exact inv_le_one_of_one_le₀ h1
        _ = volume J := by simp
    have hvol_le : volume J ≤ ENNReal.ofReal 2 := by
      calc volume J ≤ volume (Icc (-B.Tbar) B.T) := measure_mono hJ_sub
        _ = ENNReal.ofReal (B.T - (-B.Tbar)) := Real.volume_Icc
        _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith [B.hTbar_le, B.hT_le_one])
    calc ENNReal.ofReal (1 / b) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t
        ≤ ENNReal.ofReal (1 / b) * ENNReal.ofReal 2 := by gcongr; exact hint_le.trans hvol_le
      _ = ENNReal.ofReal (2 / b) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hCnn : 0 ≤ B.C_path C3 L R0 (m + 2) := by
    unfold C_path
    exact mul_nonneg (B.C_WW_nonneg hC3) (pow_nonneg B.C_mixed_nonneg _)
  calc B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 2) p q
      ≤ ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) * BTest J b 1 Xpos Zpos := hle
    _ ≤ ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) * ENNReal.ofReal (2 / b) := by gcongr
    _ = ENNReal.ofReal (2 * B.C_path C3 L R0 (m + 2) / b) := by
        rw [← ENNReal.ofReal_mul hCnn]; congr 1; ring

end ExtendedBackground

/-! ### Part 4: A later encounter (`eq:hitcost`) -/

/-- Velocity-to-position expansion persists after a final non-monotone step `|t - b| ≤ c |b - a|`
provided `C_lip * c ≤ 7 / 15`. -/
lemma later_encounter_expansion_with_step
    {X : R3 → ℝ → R3} {a b t c C_lip : ℝ}
    (hc : 0 ≤ c) (hC_lip : 0 ≤ C_lip) (hsmall : C_lip * c ≤ 7 / 15)
    (hstep : |t - b| ≤ c * |b - a|)
    {u₁ u₂ : R3}
    (hmon : (14 / 15 : ℝ) * |b - a| * ‖u₁ - u₂‖ ≤ ‖X u₁ b - X u₂ b‖)
    (hlip : ‖(X u₁ t - X u₁ b) - (X u₂ t - X u₂ b)‖ ≤ C_lip * |t - b| * ‖u₁ - u₂‖) :
    ((7 / 15 : ℝ) / (1 + c)) * |t - a| * ‖u₁ - u₂‖ ≤ ‖X u₁ t - X u₂ t‖ := by
  have htri : ‖X u₁ b - X u₂ b‖ - ‖(X u₁ t - X u₁ b) - (X u₂ t - X u₂ b)‖ ≤ ‖X u₁ t - X u₂ t‖ := by
    have h := norm_add_le (X u₁ t - X u₂ t) (-((X u₁ t - X u₁ b) - (X u₂ t - X u₂ b)))
    have heq : (X u₁ t - X u₂ t) + (-((X u₁ t - X u₁ b) - (X u₂ t - X u₂ b))) = X u₁ b - X u₂ b := by
      abel
    rw [heq, norm_neg] at h
    linarith
  have hta : |t - a| ≤ (1 + c) * |b - a| := by
    have h1 : |t - a| ≤ |t - b| + |b - a| := by
      have : t - a = (t - b) + (b - a) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  have hstep_bound : C_lip * |t - b| * ‖u₁ - u₂‖ ≤ (7 / 15 : ℝ) * |b - a| * ‖u₁ - u₂‖ := by
    have h1 : C_lip * |t - b| ≤ (7 / 15 : ℝ) * |b - a| := by
      calc C_lip * |t - b| ≤ C_lip * (c * |b - a|) := mul_le_mul_of_nonneg_left hstep hC_lip
        _ = (C_lip * c) * |b - a| := by ring
        _ ≤ (7 / 15 : ℝ) * |b - a| := mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h715 : (7 / 15 : ℝ) * |b - a| * ‖u₁ - u₂‖ ≤ ‖X u₁ t - X u₂ t‖ := by linarith
  have h1c_pos : 0 < 1 + c := by linarith
  have hta_div : |t - a| / (1 + c) ≤ |b - a| := (div_le_iff₀ h1c_pos).mpr (by linarith)
  have hrew : ((7 / 15 : ℝ) / (1 + c)) * |t - a| * ‖u₁ - u₂‖ =
      (7 / 15 : ℝ) * (|t - a| / (1 + c)) * ‖u₁ - u₂‖ := by ring
  rw [hrew]
  have hle : (7 / 15 : ℝ) * (|t - a| / (1 + c)) * ‖u₁ - u₂‖ ≤ (7 / 15 : ℝ) * |b - a| * ‖u₁ - u₂‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hta_div (by norm_num)) (norm_nonneg _)
  exact hle.trans h715

/-- Helper for `eq:hitcost`: covering a single time band `[t0, t0 + d]` of length `d ≥ p`
on which `|t - a| ≥ d` by `⌈d / p⌉` intervals of length `p`. -/
private lemma later_encounter_band_le
    {μ : Measure R3} {A : ℝ} (hA : 0 ≤ A)
    (hμ_ball : ∀ (v : R3) (r : ℝ), 0 ≤ r → μ (Metric.closedBall v r) ≤ ENNReal.ofReal (A * r ^ 2))
    {S : Set R3} {I : Set ℝ} {X : R3 → ℝ → R3} {Z : ℝ → R3} {a t0 d p c_exp V : ℝ}
    (hp : 0 < p) (hpd : p ≤ d) (hc_exp : 0 < c_exp) (hV : 0 ≤ V)
    (hband : ∀ t ∈ Icc t0 (t0 + d), d ≤ |t - a|)
    (hexp : ∀ u₁ u₂ : R3, ∀ t ∈ I, c_exp * |t - a| * ‖u₁ - u₂‖ ≤ ‖X u₁ t - X u₂ t‖)
    (hX_lip : ∀ u ∈ S, ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖X u t₁ - X u t₂‖ ≤ V * |t₁ - t₂|)
    (hZ_lip : ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖Z t₁ - Z t₂‖ ≤ V * |t₁ - t₂|) :
    μ {u : R3 | u ∈ S ∧ ∃ t ∈ I, t ∈ Icc t0 (t0 + d) ∧ ‖X u t - Z t‖ ≤ p} ≤
      ENNReal.ofReal (2 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / d)) := by
  have hd : 0 < d := lt_of_lt_of_le hp hpd
  let N : ℕ := Nat.ceil (d / p)
  let r : ℝ := ((2 + 2 * V) / c_exp) * (p / d)
  have hr_nn : 0 ≤ r := by positivity
  let J : ℕ → Set ℝ := fun j => Icc (t0 + (j : ℝ) * p) (t0 + ((j : ℝ) + 1) * p)
  let Ej : ℕ → Set R3 := fun j =>
    {u : R3 | u ∈ S ∧ ∃ t ∈ I, t ∈ Icc t0 (t0 + d) ∧ t ∈ J j ∧ ‖X u t - Z t‖ ≤ p}
  -- Cover the band by `⋃ j ∈ Finset.range N, Ej j`.
  have hcov : {u : R3 | u ∈ S ∧ ∃ t ∈ I, t ∈ Icc t0 (t0 + d) ∧ ‖X u t - Z t‖ ≤ p} ⊆
      ⋃ j ∈ Finset.range N, Ej j := by
    rintro u ⟨hu, t, htI, ⟨ht1, ht2⟩, hhit⟩
    have hq_nn : 0 ≤ (t - t0) / p := div_nonneg (by linarith) hp.le
    let j : ℕ := min (Nat.floor ((t - t0) / p)) (N - 1)
    have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : d / p ≤ (0 : ℝ) := by
        have := Nat.le_ceil (d / p)
        simpa [N, h0] using this
      have : 0 < d / p := div_pos hd hp
      linarith)
    have hj_lt : j < N := by omega
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hu, t, htI, ⟨ht1, ht2⟩, ⟨?_, ?_⟩, hhit⟩
    · have hj_le : (j : ℝ) ≤ (t - t0) / p := by
        have h1 : j ≤ Nat.floor ((t - t0) / p) := Nat.min_le_left _ _
        have h2 : ((j : ℕ) : ℝ) ≤ ((Nat.floor ((t - t0) / p) : ℕ) : ℝ) := by exact_mod_cast h1
        exact h2.trans (Nat.floor_le hq_nn)
      have hmul : (j : ℝ) * p ≤ t - t0 := (le_div_iff₀ hp).mp hj_le
      linarith
    · by_cases hcase : Nat.floor ((t - t0) / p) ≤ N - 1
      · have hj_eq : j = Nat.floor ((t - t0) / p) := Nat.min_eq_left hcase
        have hlt : (t - t0) / p < (j : ℝ) + 1 := by
          rw [hj_eq]; exact Nat.lt_floor_add_one _
        have hmul : t - t0 < ((j : ℝ) + 1) * p := (div_lt_iff₀ hp).mp hlt
        linarith
      · have hj_eq : j = N - 1 := Nat.min_eq_right (by omega)
        have hN_eq : ((j : ℝ) + 1) = (N : ℝ) := by
          rw [hj_eq]; exact_mod_cast Nat.sub_add_cancel hN_pos
        rw [hN_eq]
        have hceil : d / p ≤ (N : ℝ) := Nat.le_ceil (d / p)
        have hmul : d ≤ (N : ℝ) * p := (div_le_iff₀ hp).mp hceil
        linarith
  -- Each `Ej j` lies in a closed ball of radius `r`, hence has measure `≤ ENNReal.ofReal (A * r^2)`.
  have hEj_le : ∀ j ∈ Finset.range N, μ (Ej j) ≤ ENNReal.ofReal (A * r ^ 2) := by
    intro j _
    by_cases hne : (Ej j).Nonempty
    · rcases hne with ⟨u0, _, t0', ht0'I, ht0'band, ht0'J, hhit0⟩
      have hsub_ball : Ej j ⊆ Metric.closedBall u0 r := by
        rintro u ⟨hu, t, htI, _, htJ, hhit⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdt : |t - t0'| ≤ p := by
          rw [abs_le]
          exact ⟨by linarith [htJ.1, ht0'J.2], by linarith [htJ.2, ht0'J.1]⟩
        have hdt' : |t0' - t| ≤ p := by rwa [abs_sub_comm]
        have hXdiff : ‖X u t0' - X u0 t0'‖ ≤ (2 + 2 * V) * p := by
          have heq : X u t0' - X u0 t0' =
              (X u t0' - X u t) + (X u t - Z t) + (Z t - Z t0') + (Z t0' - X u0 t0') := by abel
          rw [heq]
          have h1 := norm_add_le ((X u t0' - X u t) + (X u t - Z t) + (Z t - Z t0')) (Z t0' - X u0 t0')
          have h2 := norm_add_le ((X u t0' - X u t) + (X u t - Z t)) (Z t - Z t0')
          have h3 := norm_add_le (X u t0' - X u t) (X u t - Z t)
          have h4 := hX_lip u hu t0' ht0'I t htI
          have h5 := hZ_lip t htI t0' ht0'I
          have h6 : ‖Z t0' - X u0 t0'‖ ≤ p := by rw [norm_sub_rev]; exact hhit0
          nlinarith
        have hexp0 := hexp u u0 t0' ht0'I
        have hd0 : d ≤ |t0' - a| := hband t0' ht0'band
        have hmul : c_exp * d * ‖u - u0‖ ≤ (2 + 2 * V) * p := by
          have : c_exp * d * ‖u - u0‖ ≤ c_exp * |t0' - a| * ‖u - u0‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd0 hc_exp.le) (norm_nonneg _)
          linarith
        have hcd_pos : 0 < c_exp * d := mul_pos hc_exp hd
        have hdiv : ‖u - u0‖ ≤ ((2 + 2 * V) * p) / (c_exp * d) :=
          (le_div_iff₀ hcd_pos).mpr (by linarith)
        have hrew : ((2 + 2 * V) * p) / (c_exp * d) = r := by
          dsimp only [r]; ring
        linarith
      exact (measure_mono hsub_ball).trans (hμ_ball u0 r hr_nn)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
  -- Sum over `j ∈ Finset.range N` and bound `N ≤ 2 * (d / p)`.
  have hN_le : (N : ℝ) ≤ 2 * (d / p) := by
    have h1 : (N : ℝ) < d / p + 1 := Nat.ceil_lt_add_one (div_nonneg hd.le hp.le)
    have h2 : (1 : ℝ) ≤ d / p := (one_le_div hp).mpr hpd
    linarith
  calc μ {u : R3 | u ∈ S ∧ ∃ t ∈ I, t ∈ Icc t0 (t0 + d) ∧ ‖X u t - Z t‖ ≤ p}
      ≤ μ (⋃ j ∈ Finset.range N, Ej j) := measure_mono hcov
    _ ≤ ∑ j ∈ Finset.range N, μ (Ej j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal (A * r ^ 2) := Finset.sum_le_sum hEj_le
    _ = (N : ℝ≥0∞) * ENNReal.ofReal (A * r ^ 2) := by simp
    _ = ENNReal.ofReal ((N : ℝ) * (A * r ^ 2)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / d)) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : (N : ℝ) * (A * r ^ 2) ≤ (2 * (d / p)) * (A * r ^ 2) :=
          mul_le_mul_of_nonneg_right hN_le (by positivity)
        have h2 : (2 * (d / p)) * (A * r ^ 2) = 2 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / d) := by
          dsimp only [r]; field_simp [ne_of_gt hp, ne_of_gt hd, ne_of_gt hc_exp]
        linarith

/-- **A later encounter (`eq:hitcost`)**: if `μ` assigns mass at most `A * r²` to every velocity
ball of radius `r`, the velocity-to-position map expands by at least `c_exp * |t - a|`, and
both `X u` for `u ∈ S` and `Z` have speed at most `V` on `I`, then for all `0 < p ≤ D`:
`μ {u | ∃ t ∈ I, D ≤ |t - a| ∧ ‖X u t - Z t‖ ≤ p} ≤ 8 * A * ((2 + 2 * V) / c_exp)² * (p / D)`. -/
theorem later_encounter_measure_restricted_le
    {μ : Measure R3} {A : ℝ} (hA : 0 ≤ A)
    (hμ_ball : ∀ (v : R3) (r : ℝ), 0 ≤ r → μ (Metric.closedBall v r) ≤ ENNReal.ofReal (A * r ^ 2))
    {S : Set R3} {I : Set ℝ} {X : R3 → ℝ → R3} {Z : ℝ → R3} {a D p c_exp V : ℝ}
    (hp : 0 < p) (hpD : p ≤ D) (hc_exp : 0 < c_exp) (hV : 0 ≤ V)
    (hexp : ∀ u₁ u₂ : R3, ∀ t ∈ I, c_exp * |t - a| * ‖u₁ - u₂‖ ≤ ‖X u₁ t - X u₂ t‖)
    (hX_lip : ∀ u ∈ S, ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖X u t₁ - X u t₂‖ ≤ V * |t₁ - t₂|)
    (hZ_lip : ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖Z t₁ - Z t₂‖ ≤ V * |t₁ - t₂|) :
    μ {u : R3 | u ∈ S ∧ ∃ t ∈ I, D ≤ |t - a| ∧ ‖X u t - Z t‖ ≤ p} ≤
      ENNReal.ofReal (8 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / D)) := by
  have hD : 0 < D := lt_of_lt_of_le hp hpD
  let d : ℕ → ℝ := fun k => (2 : ℝ) ^ k * D
  let Epos : ℕ → Set R3 := fun k =>
    {u : R3 | u ∈ S ∧ ∃ t ∈ I, t ∈ Icc (a + d k) (a + d k + d k) ∧ ‖X u t - Z t‖ ≤ p}
  let Eneg : ℕ → Set R3 := fun k =>
    {u : R3 | u ∈ S ∧ ∃ t ∈ I, t ∈ Icc (a - 2 * d k) (a - 2 * d k + d k) ∧ ‖X u t - Z t‖ ≤ p}
  -- Cover `{|t - a| ≥ D}` by the dyadic bands `Epos k ∪ Eneg k`.
  have hcov : {u : R3 | u ∈ S ∧ ∃ t ∈ I, D ≤ |t - a| ∧ ‖X u t - Z t‖ ≤ p} ⊆
      ⋃ k : ℕ, (Epos k ∪ Eneg k) := by
    rintro u ⟨hu, t, htI, hD_le, hhit⟩
    have hpow : ∃ k : ℕ, |t - a| ≤ (2 : ℝ) ^ (k + 1) * D := by
      obtain ⟨N, hN⟩ := exists_nat_gt (|t - a| / D)
      refine ⟨N, ?_⟩
      have h1 : (N : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
        have := Nat.lt_two_pow_self (n := N + 1)
        have h2 : (N : ℝ) < ((2 ^ (N + 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_succ_self N).trans this
        simpa using h2.le
      exact (div_le_iff₀ hD).mp (hN.le.trans h1)
    classical
    let k := Nat.find hpow
    have hk_le : |t - a| ≤ 2 * d k := by
      have := Nat.find_spec hpow
      dsimp only [d, k]
      rw [pow_succ'] at this; linarith
    have hk_ge : d k ≤ |t - a| := by
      cases hk_eq : Nat.find hpow with
      | zero => simpa [d, k, hk_eq] using hD_le
      | succ m =>
        have hmin := Nat.find_min hpow (by omega : m < Nat.find hpow)
        push Not at hmin
        simpa [d, k, hk_eq] using hmin.le
    refine mem_iUnion.mpr ⟨k, ?_⟩
    by_cases hsign : a ≤ t
    · left
      have habs : |t - a| = t - a := abs_of_nonneg (by linarith)
      rw [habs] at hk_le hk_ge
      exact ⟨hu, t, htI, ⟨by linarith, by linarith⟩, hhit⟩
    · right
      have hlt : t < a := lt_of_not_ge hsign
      have habs : |t - a| = a - t := by rw [abs_of_nonpos (by linarith)]; ring
      rw [habs] at hk_le hk_ge
      exact ⟨hu, t, htI, ⟨by linarith, by linarith⟩, hhit⟩
  have hband_k : ∀ k : ℕ,
      μ (Epos k ∪ Eneg k) ≤
        ENNReal.ofReal (4 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / D)) * ((2 : ℝ≥0∞)⁻¹) ^ k := by
    intro k
    have hdk_ge : D ≤ d k := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      dsimp only [d]; nlinarith
    have hpd_k : p ≤ d k := hpD.trans hdk_ge
    have hpos_le : μ (Epos k) ≤ ENNReal.ofReal (2 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / d k)) :=
      later_encounter_band_le hA hμ_ball hp hpd_k hc_exp hV
        (fun t ht => by
          have : 0 ≤ t - a := by linarith [ht.1, lt_of_lt_of_le hp hpd_k]
          rw [abs_of_nonneg this]; linarith [ht.1])
        hexp hX_lip hZ_lip
    have hneg_le : μ (Eneg k) ≤ ENNReal.ofReal (2 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / d k)) :=
      later_encounter_band_le hA hμ_ball hp hpd_k hc_exp hV
        (fun t ht => by
          have : t - a ≤ 0 := by linarith [ht.2, lt_of_lt_of_le hp hpd_k]
          rw [abs_of_nonpos this]; linarith [ht.2])
        hexp hX_lip hZ_lip
    calc μ (Epos k ∪ Eneg k)
        ≤ μ (Epos k) + μ (Eneg k) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / d k)) +
            ENNReal.ofReal (2 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / d k)) :=
          add_le_add hpos_le hneg_le
      _ = ENNReal.ofReal ((4 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / D)) * ((2 : ℝ)⁻¹) ^ k) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          dsimp only [d]
          have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
          rw [inv_pow]
          field_simp [ne_of_gt hD, h2k]; ring
      _ = ENNReal.ofReal (4 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / D)) * ((2 : ℝ≥0∞)⁻¹) ^ k := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
          simp
  calc μ {u : R3 | u ∈ S ∧ ∃ t ∈ I, D ≤ |t - a| ∧ ‖X u t - Z t‖ ≤ p}
      ≤ μ (⋃ k : ℕ, (Epos k ∪ Eneg k)) := measure_mono hcov
    _ ≤ ∑' k : ℕ, μ (Epos k ∪ Eneg k) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / D)) * ((2 : ℝ≥0∞)⁻¹) ^ k :=
        tsum_le_tsum hband_k
    _ = ENNReal.ofReal (4 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / D)) * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (4 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / D)) * 2 := by
        rw [ENNReal.tsum_geometric]
        congr 1
        have : (1 - (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.sub_eq_of_eq_add (by simp)]
          rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        rw [this, inv_inv]
    _ = ENNReal.ofReal (8 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / D)) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring


/-- The later-encounter bound when the speed restriction holds for all launch velocities. -/
theorem later_encounter_measure_le
    {μ : Measure R3} {A : ℝ} (hA : 0 ≤ A)
    (hμ_ball : ∀ (v : R3) (r : ℝ), 0 ≤ r → μ (Metric.closedBall v r) ≤ ENNReal.ofReal (A * r ^ 2))
    {I : Set ℝ} {X : R3 → ℝ → R3} {Z : ℝ → R3} {a D p c_exp V : ℝ}
    (hp : 0 < p) (hpD : p ≤ D) (hc_exp : 0 < c_exp) (hV : 0 ≤ V)
    (hexp : ∀ u₁ u₂ : R3, ∀ t ∈ I, c_exp * |t - a| * ‖u₁ - u₂‖ ≤ ‖X u₁ t - X u₂ t‖)
    (hX_lip : ∀ u : R3, ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖X u t₁ - X u t₂‖ ≤ V * |t₁ - t₂|)
    (hZ_lip : ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖Z t₁ - Z t₂‖ ≤ V * |t₁ - t₂|) :
    μ {u : R3 | ∃ t ∈ I, D ≤ |t - a| ∧ ‖X u t - Z t‖ ≤ p} ≤
      ENNReal.ofReal (8 * A * ((2 + 2 * V) / c_exp) ^ 2 * (p / D)) := by
  simpa only [mem_univ, true_and] using
    later_encounter_measure_restricted_le (S := univ) hA hμ_ball hp hpD hc_exp hV hexp
      (fun u _ => hX_lip u) hZ_lip

end Section2
end CoulombR3
