import CoulombR3.Section1.FirstMoment
import Mathlib.Analysis.ODE.PicardLindelof

/-! Integral flows for a fixed integrable forcing and the linear response
equation. Time continuity of the forcing is unnecessary. -/

open Set MeasureTheory Filter Function
open scoped Interval NNReal Topology

namespace CoulombR3.Section2
open CoulombR3.Section1

private noncomputable def roughClamp {a b : ℝ} (h : a ≤ b) (t : ℝ) : Icc a b :=
  ⟨max a (min b t), le_max_left .., max_le h (min_le_left ..)⟩

private theorem roughClamp_continuous {a b : ℝ} (h : a ≤ b) : Continuous (roughClamp h) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private theorem roughClamp_eq {a b : ℝ} (h : a ≤ b) {t : ℝ} (ht : t ∈ Icc a b) :
    roughClamp h t = ⟨t, ht⟩ := by
  apply Subtype.ext
  change max a (min b t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 1700000 in
/-- Existence of an integral trajectory on the full compact interval.
A factorial estimate makes an iterate of the integral map a contraction. -/
theorem rough_integral_flow_exists [CompleteSpace E] {a b s K : ℝ}
    (hs : s ∈ Icc a b) (hK : 0 ≤ K) (F : ℝ → E → E)
    (hi : ∀ x : ℝ → E, ContinuousOn x (Icc a b) →
      IntegrableOn (fun t => F t (x t)) (Icc a b))
    (hLip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    (x₀ : E) :
    ∃ x : ℝ → E, ContinuousOn x (Icc a b) ∧
      ∀ t ∈ Icc a b, x t = x₀ + ∫ u in s..t, F u (x u) := by
  have hab := hs.1.trans hs.2
  let J := Icc a b
  let ext (z : C(J, E)) (t : ℝ) := z (roughClamp hab t)
  have hc (z : C(J, E)) : Continuous (ext z) := z.continuous.comp (roughClamp_continuous hab)
  have hint (z : C(J, E)) : IntervalIntegrable (fun t => F t (ext z t)) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    exact hi _ (hc z).continuousOn
  let T (z : C(J, E)) : C(J, E) :=
    ⟨fun t => x₀ + ∫ u in s..(t : ℝ), F u (ext z u), by
      have h := intervalIntegral.continuousOn_primitive_interval' (hint z)
        (uIcc_of_le hab ▸ hs : s ∈ uIcc a b)
      exact continuous_const.add ((uIcc_of_le hab ▸ h).comp_continuous continuous_subtypeVal Subtype.property)⟩
  have hstep (u v : C(J, E)) (t : J) :
      ‖T u t - T v t‖ ≤ ∫ w in uIoc s t, K * ‖ext u w - ext v w‖ := by
    have hsub : uIcc s (t : ℝ) ⊆ uIcc a b := by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hs t.2
    have hu := (hint u).mono_set hsub
    have hv := (hint v).mono_set hsub
    change ‖(x₀ + ∫ w in s..(t : ℝ), F w (ext u w)) -
      (x₀ + ∫ w in s..(t : ℝ), F w (ext v w))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hu hv]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    have hright : IntervalIntegrable (fun w => K * ‖ext u w - ext v w‖) volume s t :=
      (continuous_const.mul ((hc u).sub (hc v)).norm).intervalIntegrable _ _
    exact setIntegral_mono_on (hu.sub hv).norm.def' hright.def' measurableSet_uIoc fun w hw =>
      hLip w ((uIcc_subset_Icc hs t.2) (uIoc_subset_uIcc hw)) _ _
  have hiter (u v : C(J, E)) (n : ℕ) (t : J) :
      ‖T^[n] u t - T^[n] v t‖ ≤ (K * |(t : ℝ) - s|) ^ n / (n.factorial : ℝ) * dist u v := by
    induction n generalizing t with
    | zero =>
      simpa [dist_eq_norm] using (ContinuousMap.norm_coe_le_norm (f := u - v) t)
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      refine (hstep (T^[n] u) (T^[n] v) t).trans ?_
      let c := K ^ n * K / (n.factorial : ℝ) * dist u v
      have hi' : IntegrableOn (fun w : ℝ => c * |w - s| ^ n) (uIoc s t) :=
        ((continuous_const.mul ((continuous_id.sub continuous_const).abs.pow n)).intervalIntegrable s t).def'
      have hbase : IntegrableOn (fun w => K * ‖ext (T^[n] u) w - ext (T^[n] v) w‖)
          (uIoc s t) := ((continuous_const.mul ((hc _).sub (hc _)).norm).intervalIntegrable s t).def'
      calc
        _ ≤ ∫ w in uIoc s t, c * |w - s| ^ n := by
          refine setIntegral_mono_on hbase hi' measurableSet_uIoc fun w hw => ?_
          have hJ : w ∈ J := (uIcc_subset_Icc hs t.2) (uIoc_subset_uIcc hw)
          have hb := mul_le_mul_of_nonneg_left (ih (⟨w, hJ⟩ : J)) hK
          simpa only [ext, roughClamp_eq hab hJ] using hb.trans_eq (by dsimp [c]; rw [mul_pow]; ring)
        _ = _ := by
          rw [integral_const_mul, integral_pow_abs_sub_uIoc]
          dsimp [c]
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow, pow_succ K]
          have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
          have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp
  let D := b - a
  have hD : 0 ≤ D := sub_nonneg.mpr hab
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (K * D)).eventually_lt_const
      (show (0 : ℝ) < 1 / 2 by norm_num))
  have hcoef : (K * D) ^ n / (n.factorial : ℝ) < 1 / 2 := hn n le_rfl
  have H : ContractingWith (1 / 2 : ℝ≥0) (T^[n]) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    apply (ContinuousMap.dist_le (f := T^[n] u) (g := T^[n] v) (by positivity)).2
    intro t
    rw [dist_eq_norm]
    refine (hiter u v n t).trans ?_
    have hspan : |(t : ℝ) - s| ≤ D := abs_le.2
      ⟨by dsimp [D]; linarith [t.2.1, hs.2], by dsimp [D]; linarith [t.2.2, hs.1]⟩
    exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hK (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hspan hK) _) (by positivity)).trans hcoef.le) dist_nonneg
  let z := H.fixedPoint (T^[n])
  have hfix : T z = z := H.isFixedPt_fixedPoint_iterate
  refine ⟨ext z, (hc z).continuousOn, fun t ht => ?_⟩
  have h := congrArg (fun w : C(J, E) => w ⟨t, ht⟩) hfix
  change x₀ + (∫ u in s..t, F u (ext z u)) = z ⟨t, ht⟩ at h
  have he : ext z t = z ⟨t, ht⟩ := by dsimp [ext]; rw [roughClamp_eq hab ht]
  rw [he]
  exact h.symm

private theorem rough_gronwall_forward {a b K A : ℝ} {φ : ℝ → ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hA : 0 ≤ A) (hcont : ContinuousOn φ (Icc a b))
    (hφ : ∀ t ∈ Icc a b, φ t ≤ A + ∫ u in a..t, K * φ u) :
    ∀ t ∈ Icc a b, φ t ≤ A * Real.exp (K * (t - a)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hB : ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc a b, φ t ≤ M :=
    ⟨max 0 M, le_max_left .., fun t ht => (hM ⟨t, ht, rfl⟩).trans (le_max_right ..)⟩
  intro t ht
  have hg := integral_gronwall hab hA (w := fun _ => K) intervalIntegrable_const
    (fun _ _ => hK) hB ((continuousOn_const.mul hcont).intervalIntegrable_of_Icc hab) hφ t ht
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a) K] using hg

/-- Gronwall for both time directions, with the error integral measured
over the unoriented time interval. -/
theorem rough_gronwall_unordered {a b s K A : ℝ} {φ : ℝ → ℝ}
    (hs : s ∈ Icc a b) (hK : 0 ≤ K) (hA : 0 ≤ A) (hcont : ContinuousOn φ (Icc a b))
    (hφ : ∀ t ∈ Icc a b, φ t ≤ A + ∫ u in uIoc s t, K * φ u) :
    ∀ t ∈ Icc a b, φ t ≤ A * Real.exp (K * |t - s|) := by
  intro t ht
  by_cases hst : s ≤ t
  · have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    refine rough_gronwall_forward hs.2 hK hA (hcont.mono hsub) ?_ t ⟨hst, ht.2⟩
    intro v hv
    rw [intervalIntegral.integral_of_le hv.1, ← uIoc_of_le hv.1]
    exact hφ v (hsub hv)
  · have hts := le_of_not_ge hst
    let r (u : ℝ) := s - u
    have hr : MapsTo r (Icc 0 (s - a)) (Icc a b) := by
      intro u hu
      exact ⟨by dsimp [r]; linarith [hu.2], by dsimp [r]; linarith [hu.1, hs.2]⟩
    have hrc : Continuous r := continuous_const.sub continuous_id
    have hh := rough_gronwall_forward (sub_nonneg.mpr hs.1) hK hA
      (hcont.comp hrc.continuousOn hr) (φ := φ ∘ r) ?_ (s - t)
      ⟨sub_nonneg.mpr hts, sub_le_sub_left ht.1 _⟩
    · simpa only [Function.comp_apply, r, sub_sub_cancel, sub_zero, abs_of_nonpos (sub_nonpos.mpr hts),
        neg_sub] using hh
    · intro u hu
      have hsu : s - u ≤ s := sub_le_self _ hu.1
      change φ (s - u) ≤ A + ∫ w in 0..u, (fun v => K * φ v) (s - w)
      rw [intervalIntegral.integral_comp_sub_left (fun v => K * φ v), sub_zero,
        intervalIntegral.integral_of_le hsu, ← uIoc_of_ge hsu]
      exact hφ _ (hr hu)

private theorem rough_flow_difference {a b s K A : ℝ}
    {x y : ℝ → E} {f : ℝ → E}
    (hs : s ∈ Icc a b) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hf : IntegrableOn f (Icc a b))
    (hEq : ∀ t ∈ Icc a b, x t - y t = (x s - y s) + ∫ u in s..t, f u)
    (hLip : ∀ t ∈ Icc a b, ‖f t‖ ≤ K * ‖x t - y t‖ + A) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤
      (‖x s - y s‖ + A * (b - a)) * Real.exp (K * |t - s|) := by
  have hab := hs.1.trans hs.2
  refine rough_gronwall_unordered hs hK (by positivity) (hx.sub hy).norm ?_
  intro t ht
  have hnrm : ‖x t - y t‖ ≤ ‖x s - y s‖ + ∫ u in uIoc s t, ‖f u‖ := by
    rw [hEq t ht]
    exact (norm_add_le ..).trans (add_le_add_right intervalIntegral.norm_integral_le_integral_norm_uIoc _)
  have hsub := uIcc_subset_Icc hs ht
  have hi : IntervalIntegrable f volume s t := (hf.mono_set hsub).intervalIntegrable
  have hφ : IntervalIntegrable (fun u => K * ‖x u - y u‖) volume s t :=
    ((continuousOn_const.mul (hx.sub hy).norm).mono hsub).intervalIntegrable
  have hm := setIntegral_mono_on hi.norm.def' (hφ.add intervalIntegrable_const).def'
    measurableSet_uIoc (fun u hu => hLip u (hsub (uIoc_subset_uIcc hu)))
  have hlen : |t - s| ≤ b - a := abs_le.2
    ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  rw [integral_add hφ.def' intervalIntegrable_const.def', setIntegral_const,
    Measure.real, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at hm
  nlinarith only [hnrm, hm, mul_le_mul_of_nonneg_right hlen hA]

/-- A family of integral solutions, parametrized by its initial phase. -/
structure RoughIntegralFlow (a b s : ℝ) (F : ℝ → E → E) where
  atPhase : E → ℝ → E
  continuousOn : ∀ z, ContinuousOn (atPhase z) (Icc a b)
  equation : ∀ z t, t ∈ Icc a b → atPhase z t = z + ∫ u in s..t, F u (atPhase z u)

noncomputable def RoughIntegralFlow.construct [CompleteSpace E] {a b s K : ℝ}
    (hs : s ∈ Icc a b) (hK : 0 ≤ K) (F : ℝ → E → E)
    (hi : ∀ x : ℝ → E, ContinuousOn x (Icc a b) →
      IntegrableOn (fun t => F t (x t)) (Icc a b))
    (hLip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖) :
    RoughIntegralFlow a b s F :=
  ⟨fun z => (rough_integral_flow_exists hs hK F hi hLip z).choose,
   fun z => (rough_integral_flow_exists hs hK F hi hLip z).choose_spec.1,
   fun z => (rough_integral_flow_exists hs hK F hi hLip z).choose_spec.2⟩

theorem RoughIntegralFlow.initial {a b s : ℝ} {F : ℝ → E → E}
    (U : RoughIntegralFlow a b s F) (hs : s ∈ Icc a b) (z : E) :
    U.atPhase z s = z := by rw [U.equation z s hs, intervalIntegral.integral_same, add_zero]

theorem RoughIntegralFlow.phase_lipschitz {a b s K : ℝ} {F : ℝ → E → E}
    (U : RoughIntegralFlow a b s F) (hs : s ∈ Icc a b) (hK : 0 ≤ K)
    (hInt : ∀ x : ℝ → E, ContinuousOn x (Icc a b) →
      IntegrableOn (fun t => F t (x t)) (Icc a b))
    (hLip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    (z w : E) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖U.atPhase z t - U.atPhase w t‖ ≤ ‖z - w‖ * Real.exp (K * |t - s|) := by
  have hz := hInt _ (U.continuousOn z)
  have hw := hInt _ (U.continuousOn w)
  have hEq : ∀ t ∈ Icc a b, U.atPhase z t - U.atPhase w t =
      (U.atPhase z s - U.atPhase w s) + ∫ u in s..t, F u (U.atPhase z u) - F u (U.atPhase w u) := by
    intro t ht
    have hsub := uIcc_subset_Icc hs ht
    rw [U.equation z t ht, U.equation w t ht, U.initial hs, U.initial hs,
      intervalIntegral.integral_sub (hz.mono_set hsub).intervalIntegrable (hw.mono_set hsub).intervalIntegrable]
    abel
  have h := rough_flow_difference hs hK (le_refl (0 : ℝ)) (U.continuousOn z)
    (U.continuousOn w) (hz.sub hw) hEq (fun t ht => (hLip t ht _ _).trans_eq (add_zero _).symm) t ht
  simpa only [U.initial hs, zero_mul, add_zero] using h

private theorem rough_linear_integrable [FiniteDimensional ℝ E] {a b K : ℝ} {A : ℝ → E →L[ℝ] E}
    (hab : a ≤ b) (hAm : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hA : ∀ t ∈ Icc a b, ‖A t‖ ≤ K) (hK : 0 ≤ K)
    (Z : ℝ → E →L[ℝ] E) (hZ : ContinuousOn Z (Icc a b)) :
    IntegrableOn (fun t => (A t).comp (Z t)) (Icc a b) := by
  have hZM : AEStronglyMeasurable Z (volume.restrict (Icc a b)) :=
    hZ.aestronglyMeasurable measurableSet_Icc
  have hc : Continuous (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp p.2) :=
    ((ContinuousLinearMap.compL ℝ E E E).continuous.comp continuous_fst).clm_apply continuous_snd
  have hm : AEStronglyMeasurable (fun t => (A t).comp (Z t)) (volume.restrict (Icc a b)) :=
    (hc.measurable.comp_aemeasurable (hAm.aemeasurable.prodMk hZM.aemeasurable)).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hZ.norm).bddAbove
  have hi : IntegrableOn (fun _ : ℝ => K * max 0 C) (Icc a b) := integrableOn_const measure_Icc_lt_top.ne
  exact hi.mono' hm ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
    ((A t).opNorm_comp_le (Z t)).trans (mul_le_mul (hA t ht)
      ((hC ⟨t, ht, rfl⟩).trans (le_max_right _ _)) (norm_nonneg _) hK))

set_option maxHeartbeats 2700000 in
/-- Differentiate the actual integral flow in its initial phase.
The response solves the linear Volterra equation, and the nonlinear
error is quadratic uniformly throughout the time interval. -/
theorem RoughIntegralFlow.variational [CompleteSpace E] [FiniteDimensional ℝ E] {a b s K L : ℝ}
    {F : ℝ → E → E} (U : RoughIntegralFlow a b s F)
    (hs : s ∈ Icc a b) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hInt : ∀ x : ℝ → E, ContinuousOn x (Icc a b) →
      IntegrableOn (fun t => F t (x t)) (Icc a b))
    (hLip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    (z : E) (A : ℝ → E →L[ℝ] E)
    (hAm : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hA : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hTaylor : ∀ t ∈ Icc a b, ∀ v : E,
      ‖F t v - F t (U.atPhase z t) - A t (v - U.atPhase z t)‖ ≤
        L * ‖v - U.atPhase z t‖ ^ 2) :
    ∃ V : ℝ → E →L[ℝ] E, ContinuousOn V (Icc a b) ∧
      (∀ t ∈ Icc a b,
        V t = ContinuousLinearMap.id ℝ E + ∫ u in s..t, (A u).comp (V u)) ∧
      (∀ t ∈ Icc a b, HasFDerivAt (fun v => U.atPhase v t) (V t) z) ∧
      (∀ t ∈ Icc a b, ∀ h : E, ‖U.atPhase (z + h) t - U.atPhase z t - V t h‖ ≤
        L * (b - a) * Real.exp (3 * K * (b - a)) * ‖h‖ ^ 2) := by
  have hab := hs.1.trans hs.2
  have hint := rough_linear_integrable hab hAm hA hK
  obtain ⟨V, hVc, hVe⟩ := rough_integral_flow_exists hs hK
    (fun t (W : E →L[ℝ] E) => (A t).comp W) hint
    (fun t ht x y => by
      rw [← ContinuousLinearMap.comp_sub]
      exact ((A t).opNorm_comp_le (x - y)).trans
        (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _))) (ContinuousLinearMap.id ℝ E)
  have hVs : V s = ContinuousLinearMap.id ℝ E := by simp [hVe s hs]
  have hiV := hint V hVc
  let B := b - a
  let G := Real.exp (K * B)
  have hB : 0 ≤ B := sub_nonneg.mpr hab
  have hG : 0 < G := Real.exp_pos _
  have hspan (t : ℝ) (ht : t ∈ Icc a b) : |t - s| ≤ B :=
    abs_le.2 ⟨by dsimp [B]; linarith [ht.1, hs.2], by dsimp [B]; linarith [ht.2, hs.1]⟩
  have hExp (t : ℝ) (ht : t ∈ Icc a b) : Real.exp (K * |t - s|) ≤ G :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hspan t ht) hK)
  have hrem (t : ℝ) (ht : t ∈ Icc a b) (h : E) :
      ‖U.atPhase (z + h) t - U.atPhase z t - V t h‖ ≤ L * B * Real.exp (3 * K * B) * ‖h‖ ^ 2 := by
    let x (t : ℝ) := U.atPhase (z + h) t - U.atPhase z t
    let y (t : ℝ) := V t h
    let f (t : ℝ) := F t (U.atPhase (z + h) t) - F t (U.atPhase z t) - A t (y t)
    have hx : ContinuousOn x (Icc a b) := (U.continuousOn _).sub (U.continuousOn _)
    have hy : ContinuousOn y (Icc a b) := hVc.clm_apply continuousOn_const
    have hx0 : x s = h := by simp [x, U.initial hs, add_sub_cancel_left]
    have hy0 : y s = h := by simp [y, hVs]
    have hxi := hInt _ (U.continuousOn (z + h))
    have hzi := hInt _ (U.continuousOn z)
    have hyi : IntegrableOn (fun t => A t (y t)) (Icc a b) := hiV.apply_continuousLinearMap h
    have hfi : IntegrableOn f (Icc a b) := (hxi.sub hzi).sub hyi
    have hfEq : ∀ t ∈ Icc a b, x t - y t = (x s - y s) + ∫ u in s..t, f u := by
      intro t ht'
      have hsub := uIcc_subset_Icc hs ht'
      have hxi' := (hxi.mono_set hsub).intervalIntegrable
      have hzi' := (hzi.mono_set hsub).intervalIntegrable
      have hyi' := (hyi.mono_set hsub).intervalIntegrable
      have hyeq : y t = h + ∫ u in s..t, A u (y u) := by
        change V t h = _
        rw [hVe t ht']
        change h + (∫ u in s..t, (A u).comp (V u)) h = _
        have hi' : IntervalIntegrable (fun u => (A u).comp (V u)) volume s t :=
          (hiV.mono_set hsub).intervalIntegrable
        rw [ContinuousLinearMap.intervalIntegral_apply hi' h]
        rfl
      rw [hx0, hy0, sub_self, zero_add, hyeq]
      dsimp only [f, x]
      rw [intervalIntegral.integral_sub (hxi'.sub hzi') hyi', intervalIntegral.integral_sub hxi' hzi',
        U.equation (z + h) t ht', U.equation z t ht']
      abel
    have hxb (t : ℝ) (ht : t ∈ Icc a b) : ‖x t‖ ≤ G * ‖h‖ := by
      have hh := U.phase_lipschitz hs hK hInt hLip (z + h) z t ht
      rw [add_sub_cancel_left] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (hExp t ht) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hfb (t : ℝ) (ht : t ∈ Icc a b) : ‖f t‖ ≤ K * ‖x t - y t‖ + L * (G * ‖h‖) ^ 2 := by
      let err := F t (U.atPhase (z + h) t) - F t (U.atPhase z t) - A t (x t)
      have he : f t = A t (x t - y t) + err := by dsimp only [f, err]; rw [map_sub]; abel
      rw [he]
      have hA' := ((A t).le_opNorm (x t - y t)).trans (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _))
      have hb := (hTaylor t ht (U.atPhase (z + h) t)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hxb t ht) 2) hL)
      exact (norm_add_le ..).trans (add_le_add hA' hb)
    have hres := rough_flow_difference hs hK (by positivity : 0 ≤ L * (G * ‖h‖) ^ 2)
      hx hy hfi hfEq hfb t ht
    rw [hx0, hy0, sub_self, norm_zero, zero_add] at hres
    refine hres.trans ((mul_le_mul_of_nonneg_left (hExp t ht) (by positivity)).trans_eq ?_)
    have hE : G ^ 2 * G = Real.exp (3 * K * B) := by
      rw [pow_two]; dsimp [G]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [mul_pow]
    calc
      _ = L * B * (G ^ 2 * G) * ‖h‖ ^ 2 := by ring
      _ = _ := by rw [hE]
  refine ⟨V, hVc, hVe, ?_, hrem⟩
  intro t ht
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let C := L * B * Real.exp (3 * K * B)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < ε / (1 + C) by positivity)] with h hh
  have hsmall : ‖h‖ ≤ ε / (1 + C) := by
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using hh : ‖h‖ < _).le
  refine (hrem t ht h).trans ?_
  have he := (le_div_iff₀ (show 0 < 1 + C by positivity)).1 hsmall
  change C * ‖h‖ ^ 2 ≤ ε * ‖h‖
  nlinarith only [mul_le_mul_of_nonneg_right he (norm_nonneg h), sq_nonneg ‖h‖]

/-- Change the observation time in the response equation on any smooth
piece of the field. The response itself remains continuous at breaks. -/
theorem rough_variational_time_derivative [CompleteSpace E] [FiniteDimensional ℝ E]
    {a b s K t : ℝ} {A V : ℝ → E →L[ℝ] E}
    (hs : s ∈ Icc a b) (hK : 0 ≤ K)
    (hAm : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hA : ∀ v ∈ Icc a b, ‖A v‖ ≤ K)
    (hV : ContinuousOn V (Icc a b))
    (hEq : ∀ v ∈ Icc a b, V v = ContinuousLinearMap.id ℝ E + ∫ u in s..v, (A u).comp (V u))
    (ht : t ∈ interior (Icc a b)) (hAc : ContinuousAt A t) :
    HasDerivAt V ((A t).comp (V t)) t := by
  have hJ : Icc a b ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have hf := rough_linear_integrable (hs.1.trans hs.2) hAm hA hK V hV
  have ht' := interior_subset ht
  have hfi : IntervalIntegrable (fun u => (A u).comp (V u)) volume s t :=
    (hf.mono_set (uIcc_subset_Icc hs ht')).intervalIntegrable
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hf.aestronglyMeasurable hJ
  have hc := hAc.clm_comp ((hV t ht').continuousAt hJ)
  have hd := (intervalIntegral.integral_hasDerivAt_right hfi hm hc).const_add
    (ContinuousLinearMap.id ℝ E)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hJ] with v hv
  exact hEq v hv

/-- The response equation along one tangent vector, with arbitrary end
times. The formula also permits reanchoring through a fixed translation. -/
theorem rough_variational_apply [CompleteSpace E] [FiniteDimensional ℝ E]
    {a b s K : ℝ} {A V : ℝ → E →L[ℝ] E}
    (hs : s ∈ Icc a b) (hK : 0 ≤ K)
    (hAm : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hA : ∀ v ∈ Icc a b, ‖A v‖ ≤ K)
    (hV : ContinuousOn V (Icc a b))
    (hEq : ∀ v ∈ Icc a b, V v = ContinuousLinearMap.id ℝ E + ∫ u in s..v, (A u).comp (V u))
    (q : E) :
    IntegrableOn (fun t => A t (V t q)) (Icc a b) ∧
      ∀ u ∈ Icc a b, ∀ t ∈ Icc a b, V t q - V u q = ∫ r in u..t, A r (V r q) := by
  have hf := rough_linear_integrable (hs.1.trans hs.2) hAm hA hK V hV
  refine ⟨hf.apply_continuousLinearMap q, ?_⟩
  have hi (u : ℝ) (hu : u ∈ Icc a b) : IntervalIntegrable (fun r => (A r).comp (V r)) volume s u :=
    (hf.mono_set (uIcc_subset_Icc hs hu)).intervalIntegrable
  have hsol (u : ℝ) (hu : u ∈ Icc a b) : V u q = q + ∫ r in s..u, A r (V r q) := by
    rw [hEq u hu]
    change q + (∫ r in s..u, (A r).comp (V r)) q = _
    rw [ContinuousLinearMap.intervalIntegral_apply (hi u hu) q]
    rfl
  intro u hu t ht
  have hfq : IntegrableOn (fun r => A r (V r q)) (Icc a b) := hf.apply_continuousLinearMap q
  have hiq (v : ℝ) (hv : v ∈ Icc a b) :
      IntervalIntegrable (fun r => A r (V r q)) volume s v :=
    (hfq.mono_set (uIcc_subset_Icc hs hv)).intervalIntegrable
  rw [hsol t ht, hsol u hu, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (hiq t ht) (hiq u hu)]

/-- Restart an existing integral trajectory at any of its times. -/
theorem RoughIntegralFlow.restart_equation {a b s : ℝ} {F : ℝ → E → E}
    (U : RoughIntegralFlow a b s F) (hs : s ∈ Icc a b)
    (hInt : ∀ x : ℝ → E, ContinuousOn x (Icc a b) →
      IntegrableOn (fun t => F t (x t)) (Icc a b))
    (z : E) {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    U.atPhase z t = U.atPhase z t₀ + ∫ u in t₀..t, F u (U.atPhase z u) := by
  have h := hInt _ (U.continuousOn z)
  have e := intervalIntegral.integral_add_adjacent_intervals
    ((h.mono_set (uIcc_subset_Icc hs ht₀)).intervalIntegrable)
    ((h.mono_set (uIcc_subset_Icc ht₀ ht)).intervalIntegrable)
  rw [U.equation z t ht, U.equation z t₀ ht₀, ← e, add_assoc]

/-- The deterministic flow transports the phase at an intermediate
time to the same trajectory, in both directions of time. -/
theorem RoughIntegralFlow.restart {a b s t₀ : ℝ} {F : ℝ → E → E}
    (U : RoughIntegralFlow a b s F) (V : RoughIntegralFlow a b t₀ F)
    (hs : s ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b) {K : ℝ} (hK : 0 ≤ K)
    (hInt : ∀ x : ℝ → E, ContinuousOn x (Icc a b) →
      IntegrableOn (fun t => F t (x t)) (Icc a b))
    (hLip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    (z : E) {t : ℝ} (ht : t ∈ Icc a b) :
    V.atPhase (U.atPhase z t₀) t = U.atPhase z t := by
  let x := V.atPhase (U.atPhase z t₀)
  let y := U.atPhase z
  have hx := V.continuousOn (U.atPhase z t₀)
  have hy := U.continuousOn z
  have hx₀ : x t₀ = y t₀ := V.initial ht₀ _
  have hxi := hInt x hx
  have hyi := hInt y hy
  have hEq : ∀ r ∈ Icc a b, x r - y r = x t₀ - y t₀ + ∫ u in t₀..r, F u (x u) - F u (y u) := by
    intro r hr
    have hsub := uIcc_subset_Icc ht₀ hr
    rw [hx₀, sub_self, zero_add,
      intervalIntegral.integral_sub (hxi.mono_set hsub).intervalIntegrable (hyi.mono_set hsub).intervalIntegrable]
    change V.atPhase (y t₀) r - U.atPhase z r = _
    rw [V.equation _ r hr, U.restart_equation hs hInt z ht₀ hr]
    abel
  have hh := rough_flow_difference ht₀ hK (le_refl (0 : ℝ)) hx hy (hxi.sub hyi) hEq
    (fun r hr => (hLip r hr _ _).trans_eq (add_zero _).symm) t ht
  simpa [hx₀, norm_le_zero_iff, sub_eq_zero, x, y] using hh

end CoulombR3.Section2
