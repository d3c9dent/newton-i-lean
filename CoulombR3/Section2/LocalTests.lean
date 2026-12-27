import CoulombR3.Section2.LocalPhysical
import CoulombR3.Section2.PulseDensity
import CoulombR3.Section2.PulsePhysical

import CoulombR3.Section1.ShellMoment
/-! The five local tests evaluated on the physical encounter measures. -/

open Set MeasureTheory
open scoped BigOperators Classical

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- An unordered interaction edge, represented by increasing particle labels. -/
def LocalEdge {k : ℕ} (P : GroupSystem k) :=
  {e : Fin k × Fin k // e.1 < e.2 ∧ P.sim e.1 e.2}

namespace LocalEdge
variable {k : ℕ} {P : GroupSystem k}

instance : Fintype (LocalEdge P) :=
  inferInstanceAs (Fintype {e : Fin k × Fin k | e.1 < e.2 ∧ P.sim e.1 e.2})

def left (e : LocalEdge P) : Fin k := e.val.1
def right (e : LocalEdge P) : Fin k := e.val.2

def Adj (e f : LocalEdge P) : Prop :=
  e ≠ f ∧ (e.left = f.left ∨ e.left = f.right ∨ e.right = f.left ∨ e.right = f.right)

noncomputable def neighbors (e : LocalEdge P) : Finset (LocalEdge P) :=
  Finset.univ.filter (Adj e)

noncomputable def omega (e : LocalEdge P) (T Tbar A₀ : ℝ) : Measure ℝ :=
  P.pulseWeightMeasure e.left e.right T Tbar A₀

noncomputable def dStar (e : LocalEdge P) (Tbar : ℝ) : Measure ℝ :=
  P.pulseDStarMeasure e.left e.right Tbar

noncomputable def initialScale (e : LocalEdge P) : ℝ :=
  P.qScale e.left e.right 0

noncomputable def dyadicScale (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

def scaleWindow (e : LocalEdge P) (n : ℕ) : Set ℝ :=
  {t | dyadicScale n / 2 < P.qScale e.left e.right (min P.t₁ (max t 0)) ∧
    P.qScale e.left e.right (min P.t₁ (max t 0)) ≤ dyadicScale n}

noncomputable def outsideMass (e : LocalEdge P) (T Tbar A₀ : ℝ) : ℝ :=
  sInf ((fun t₀ => (e.omega T Tbar A₀).real
    {t | P.N ^ (-(3 / 100 : ℝ)) < |t - t₀|}) '' Icc (-Tbar) T)

noncomputable def localD (f : LocalEdge P) (J : Set ℝ) : ℝ :=
  P.D_int f.left f.right (J ∩ Icc 0 P.t₁)

end LocalEdge

structure NoStrictFirstThree {k : ℕ} (P : GroupSystem k)
    (params : LocalTestParams) (T Tbar A₀ : ℝ) : Prop where
  weight : ∀ e f : LocalEdge P, e.Adj f → ∀ n : ℕ,
    P.N ^ params.lam < (e.omega T Tbar A₀).real (e.scaleWindow n) →
    (f.omega T Tbar A₀).real univ ≤ P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2
  slow : ∀ e f : LocalEdge P, e.Adj f → ∀ n : ℕ,
    LocalEdge.dyadicScale n ≤ P.N ^ (-params.sigma) →
    P.N ^ (-params.a) < (e.dStar Tbar).real (e.scaleWindow n) →
    (f.omega T Tbar A₀).real univ ≤ P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2
  spread : ∀ e f : LocalEdge P, e.Adj f →
    P.N ^ (1 - 3 * params.sigma) < (f.omega T Tbar A₀).real univ →
    P.N ^ (-params.a / 2) < (e.dStar Tbar).real univ →
    e.outsideMass T Tbar A₀ ≤ P.N ^ (-(1 / 1000 : ℝ))


/-- The tests are stated in strict form for use at the first test time.
The restrictions on scale and interval length keep their closed inequalities. -/
structure NoStrictPhysicalLocalTests {k : ℕ} (P : GroupSystem k)
    (params : LocalTestParams) (T Tbar A₀ : ℝ) : Prop where
  weight : ∀ e f : LocalEdge P, e.Adj f → ∀ n : ℕ,
    P.N ^ params.lam < (e.omega T Tbar A₀).real (e.scaleWindow n) →
    (f.omega T Tbar A₀).real univ ≤ P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2
  slow : ∀ e f : LocalEdge P, e.Adj f → ∀ n : ℕ,
    LocalEdge.dyadicScale n ≤ P.N ^ (-params.sigma) →
    P.N ^ (-params.a) < (e.dStar Tbar).real (e.scaleWindow n) →
    (f.omega T Tbar A₀).real univ ≤ P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2
  spread : ∀ e f : LocalEdge P, e.Adj f →
    P.N ^ (1 - 3 * params.sigma) < (f.omega T Tbar A₀).real univ →
    P.N ^ (-params.a / 2) < (e.dStar Tbar).real univ →
    e.outsideMass T Tbar A₀ ≤ P.N ^ (-(1 / 1000 : ℝ))
  deflection : ∀ e f : LocalEdge P, e.Adj f →
    P.N ^ (1 - params.rhoStar) * e.initialScale ^ 2 < (e.omega T Tbar A₀).real univ →
    (f.omega T Tbar A₀).real univ ≤ P.N ^ params.lamStar
  interval : ∀ e : LocalEdge P, ∀ a b : ℝ,
    -Tbar ≤ a → a ≤ b → b ≤ T → b - a ≤ P.N ^ (-params.nu) →
    P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale →
    P.N ^ (1 - 4 * params.chi) * e.initialScale ^ 2 < (e.omega T Tbar A₀).real (Icc a b) →
    (∑ f ∈ e.neighbors, f.localD (Icc a b)) ≤ P.N ^ (-10 * params.chi)

/-- At a pin with enough mass in the clipped angular window, the
fifth test gives the bound on the sum of incident time-restricted integrals. -/
theorem NoStrictPhysicalLocalTests.angularWindow_bound {k : ℕ} {P : GroupSystem k}
    {params : LocalTestParams} {T Tbar A₀ : ℝ}
    (h : NoStrictPhysicalLocalTests P params T Tbar A₀)
    (hTbar : 0 < Tbar) (e : LocalEdge P) {τ : ℝ} (hτ : τ ∈ Icc 0 T)
    (hq : P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale)
    (hmass : let H := P.N ^ (-params.nu)
      P.N ^ (1 - 4 * params.chi) * e.initialScale ^ 2 <
        (e.omega T Tbar A₀).real ({t | |t - τ| ≤ H / 4} ∩ Icc (-Tbar) T)) :
    (∑ f ∈ e.neighbors, f.localD ({t | |t - τ| ≤ P.N ^ (-params.nu) / 4} ∩
      Icc (-Tbar) T)) ≤ P.N ^ (-10 * params.chi) := by
  let H := P.N ^ (-params.nu)
  let a := max (-Tbar) (τ - H / 4)
  let b := min T (τ + H / 4)
  have hH := Real.rpow_pos_of_pos P.hN (-params.nu)
  have ha : a ≤ τ := max_le (by linarith [hτ.1]) (by linarith)
  have hb : τ ≤ b := le_min hτ.2 (by linarith)
  have hlen : b - a ≤ H := by
    have h1 : b ≤ τ + H / 4 := min_le_right ..
    have h2 : τ - H / 4 ≤ a := le_max_right ..
    linarith
  have hset : {t | |t - τ| ≤ H / 4} ∩ Icc (-Tbar) T = Icc a b := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, abs_le, mem_Icc, a, b, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨hl, hu⟩, ht0, ht1⟩
      exact ⟨⟨ht0, by linarith⟩, ht1, by linarith⟩
    · rintro ⟨⟨ht0, hl⟩, ht1, hu⟩
      exact ⟨⟨by linarith, by linarith⟩, ht0, ht1⟩
  change (∑ f ∈ e.neighbors, f.localD ({t | |t - τ| ≤ H / 4} ∩ Icc (-Tbar) T)) ≤ _
  rw [hset]
  exact h.interval e a b (le_max_left ..) (ha.trans hb) (min_le_left ..) hlen hq
    (by
      change _ < (e.omega T Tbar A₀).real ({t | |t - τ| ≤ H / 4} ∩ Icc (-Tbar) T) at hmass
      rwa [hset] at hmass)

set_option maxHeartbeats 1000000 in
/-- The concrete corrected trajectory witnesses isolation as soon as the
exterior force primitive is small at a reference speed. -/
noncomputable def physicalIsolatedPair {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω}
    {s : ℝ} {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P)
    (e : LocalEdge P) {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 ≤ ε)
    (hg : ∀ t ∈ Icc 0 s, ‖localPairCorrection B P e.left e.right t‖ ≤ ε * Q) :
    IsolatedPair := by
  let y (t : ℝ) := P.x e.left t - P.x e.right t
  let v (t : ℝ) := P.vRel e.left e.right t
  let g := localPairCorrection B P e.left e.right
  let F (t : ℝ) := B.E t (P.x e.left t) - B.E t (P.x e.right t)
  have hJ : Icc P.t₀ P.t₁ = Icc (0 : ℝ) s := by rw [hP.2.2.1, hP.2.2.2.1]
  have hx (i : Fin N) : ContinuousOn (P.x i) (Icc 0 s) := by
    simpa only [← hJ] using P.hx_cont i
  have hv' (i : Fin N) : ContinuousOn (P.v i) (Icc 0 s) := by
    simpa only [← hJ] using P.hv_cont i
  have hv : ContinuousOn v (Icc 0 s) := (hv' _).sub (hv' _)
  have hgc : ContinuousOn g (Icc 0 s) :=
    (continuousOn_bulkRemainderIntegral hP _ _).sub (continuousOn_bulkRemainderIntegral hP _ _)
  have hF' (i : Fin N) : ContinuousOn (fun t => B.E t (P.x i t)) (Icc 0 s) :=
    B.hE_cont.comp (continuousOn_id.prodMk (hx i))
      (fun t ht => ⟨⟨ht.1, ht.2.trans hP.2.1⟩, trivial⟩)
  have hF : ContinuousOn F (Icc 0 s) := (hF' _).sub (hF' _)
  have hsim : P.sim e.left e.right := e.property.2
  refine ⟨s, hP.1, P.N, P.hN, Q, hQ, B.L0, B.hL0, ε, hε, y, v, (fun t => v t - g t),
    g, F, (hx _).sub (hx _), hv, hv.sub hgc, hF.intervalIntegrable_of_Icc hP.1,
    ?_, ?_, ?_, hg, ?_, ?_⟩
  · intro t ht
    exact P.hsep e.left e.right hsim.1 hsim.2 t (hJ.symm ▸ ht)
  · intro a ha b hb
    have hs : uIcc a b ⊆ Icc 0 s := uIcc_subset_Icc ha hb
    have hi : IntervalIntegrable (P.v e.left) volume a b := ((hv' e.left).mono hs).intervalIntegrable
    have hj : IntervalIntegrable (P.v e.right) volume a b := ((hv' e.right).mono hs).intervalIntegrable
    change y b - y a = ∫ t in a..b, P.v e.left t - P.v e.right t
    rw [intervalIntegral.integral_sub hi hj,
      ← P.hx_int e.left a (hJ.symm ▸ ha) b (hJ.symm ▸ hb),
      ← P.hx_int e.right a (hJ.symm ▸ ha) b (hJ.symm ▸ hb)]
    unfold y
    abel
  · intro t _
    exact (sub_add_cancel _ _).symm
  · intro t ht
    exact B.hE_lip t ⟨ht.1, ht.2.trans hP.2.1⟩ _ _
  · intro a ha b hb
    exact local_pair_corrected_equation hP hsim.2 ha hb

namespace LocalEdge
variable {k : ℕ} {P : GroupSystem k}

private theorem qScale_clamped_continuous (e : LocalEdge P) (h0 : P.t₀ = 0) :
    Continuous (fun t => P.qScale e.left e.right (min P.t₁ (max t 0))) := by
  have hs : 0 ≤ P.t₁ := h0 ▸ P.ht
  have hMap : MapsTo (fun t : ℝ => min P.t₁ (max t 0)) univ P.J := by
    intro t _
    rw [GroupSystem.J, h0]
    exact ⟨le_min hs (le_max_right ..), min_le_left ..⟩
  have hcont : Continuous (fun t : ℝ => min P.t₁ (max t 0)) :=
    continuous_const.inf (continuous_id.sup continuous_const)
  exact continuousOn_univ.mp ((P.qScale_continuousOn e.property.2).comp hcont.continuousOn hMap)

theorem scaleWindow_measurable (e : LocalEdge P) (h0 : P.t₀ = 0) (n : ℕ) :
    MeasurableSet (e.scaleWindow n) := by
  have hm := (e.qScale_clamped_continuous h0).measurable
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

theorem omega_finite (e : LocalEdge P) {T Tbar A₀ : ℝ} (h0 : P.t₀ = 0)
    (hT : 0 < T) (hN3 : 3 ≤ P.N) :
    e.omega T Tbar A₀ univ ≠ ⊤ := by
  have hsep (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 < P.r e.left e.right t :=
    P.hsep _ _ e.property.2.1 e.property.2.2 t (by simpa only [h0] using ht)
  have hcont := P.pulseWeightDensity_continuousOn e.left e.right h0 e.property.2 hsep T
  have hi : IntegrableOn (P.pulseWeightDensity e.left e.right T) (Ioc 0 P.t₁) :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (Ioc 0 P.t₁)] P.pulseWeightDensity e.left e.right T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      P.pulseWeightDensity_nonneg e.left e.right (Ioc_subset_Icc_self ht) hsep hT hN3
  rw [omega, GroupSystem.pulseWeightMeasure, smul_apply, smul_eq_mul, pulseTimeMeasure,
    add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hp]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩)

/-- The entire initial atom before time spreading stays in the shell of
the initial speed after it is distributed over its negative-time window. -/
theorem weightShell_initial_lower (e : LocalEdge P) {T Tbar A₀ : ℝ} (h0 : P.t₀ = 0)
    (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀) (hN3 : 3 ≤ P.N)
    {n : ℕ} (hn₁ : dyadicScale n / 2 < e.initialScale) (hn₂ : e.initialScale ≤ dyadicScale n) :
    (A₀ * Real.log P.N)⁻¹ * (P.N * P.r e.left e.right 0 ^ 2 * e.initialScale ^ 2)⁻¹ ≤
      (e.omega T Tbar A₀).real (e.scaleWindow n) := by
  let b := P.pulseInitialWindow e.left e.right Tbar
  let w := (P.N * P.r e.left e.right 0 ^ 2 * e.initialScale ^ 2)⁻¹
  let S := (A₀ * Real.log P.N)⁻¹
  have hs : 0 ≤ P.t₁ := h0 ▸ P.ht
  have hsep (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 < P.r e.left e.right t :=
    P.hsep _ _ e.property.2.1 e.property.2.2 t (by simpa only [h0] using ht)
  have hr := hsep 0 ⟨le_rfl, hs⟩
  have hq := P.qScale_pos_of_r_pos hr
  have hb : 0 < b := lt_min hTbar (div_pos hr hq)
  have hw : 0 ≤ w := by dsimp [w]; positivity [P.hN]
  have hS : 0 ≤ S := by dsimp [S]; positivity [log_pos_of_three_le hN3]
  have hsubset : Icc (-b) 0 ⊆ e.scaleWindow n := by
    intro t ht
    change dyadicScale n / 2 < _ ∧ _ ≤ dyadicScale n
    rw [max_eq_right ht.2, min_eq_right hs]
    exact ⟨hn₁, hn₂⟩
  have hV : volume.real (Icc (-b) 0) = b := by
    rw [Measure.real, Real.volume_Icc, sub_neg_eq_add, zero_add, ENNReal.toReal_ofReal hb.le]
  have hm := e.scaleWindow_measurable h0 n
  have hf := P.pulseWeightDensity_continuousOn e.left e.right h0 e.property.2 hsep T
  rw [Measure.real, omega, GroupSystem.pulseWeightMeasure, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hS, ← Measure.real, pulseTimeMeasure_real_apply hm
      (fun t ht => P.pulseWeightDensity_nonneg _ _ ht hsep hT hN3) hf]
  change S * w ≤ S * (max (w / b) 0 * volume.real (e.scaleWindow n ∩ Icc (-b) 0) + _)
  rw [inter_eq_right.mpr hsubset, hV, max_eq_left (div_nonneg hw hb.le), div_mul_cancel₀ _ hb.ne']
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (integral_nonneg_of_ae ((ae_restrict_mem (hm.inter measurableSet_Ioc)).mono
      fun t ht => P.pulseWeightDensity_nonneg _ _ (Ioc_subset_Icc_self ht.2) hsep hT hN3))) hS

set_option maxHeartbeats 1300000 in
/-- The initial mass of a slow edge already exceeds the weight-test
threshold in its own dyadic shell. -/
theorem slow_initial_shell_lower (e : LocalEdge P) (params : LocalTestParams)
    {T Tbar A₀ : ℝ} (h0 : P.t₀ = 0) (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀)
    (hN3 : 3 ≤ P.N) (hlog : A₀ * Real.log P.N ≤ P.N ^ params.nu)
    (hslow : e.initialScale ≤ P.N ^ (-(1 / 3 : ℝ) + params.nu)) :
    ∃ n : ℕ, dyadicScale n / 2 < e.initialScale ∧ e.initialScale ≤ dyadicScale n ∧
      P.N ^ (1 / 3 - 5 * params.nu) ≤ (e.omega T Tbar A₀).real (e.scaleWindow n) := by
  have hN := P.hN
  have hs : 0 ≤ P.t₁ := h0 ▸ P.ht
  have hN1 : 1 < P.N := by linarith
  have hr : 0 < P.r e.left e.right 0 :=
    P.hsep e.left e.right e.property.2.1 e.property.2.2 0 (by simp [h0, hs])
  have hq : 0 < e.initialScale := P.qScale_pos_of_r_pos hr
  have hL := log_pos_of_three_le hN3
  have hνsmall : params.nu < 1 / 3 := by
    have h1 := params.hlam_lt
    have h2 := params.hnu_lt
    norm_num at h1
    linarith
  have hq1 : e.initialScale < 1 := hslow.trans_lt (by
    conv_rhs => rw [← Real.rpow_zero P.N]
    exact Real.rpow_lt_rpow_of_exponent_lt hN1 (by linarith))
  have hrq : P.r e.left e.right 0 ≤ e.initialScale := by
    unfold initialScale GroupSystem.qScale at hq1 ⊢
    have h : P.r e.left e.right 0 + ‖P.vRel e.left e.right 0‖ +
        (Real.sqrt (P.N * P.r e.left e.right 0))⁻¹ ≤ 1 := by
      by_contra! h
      rw [min_eq_left h.le] at hq1
      exact (lt_irrefl _) hq1
    rw [min_eq_right h]
    linarith only [norm_nonneg (P.vRel e.left e.right 0),
      inv_nonneg.mpr (Real.sqrt_nonneg (P.N * P.r e.left e.right 0))]
  obtain ⟨n, hn₁, hn₂, _⟩ := exists_dyadic_shell hq hq1.le
  have hn₁' : dyadicScale n / 2 < e.initialScale := by
    simpa only [dyadicScale, pow_succ, mul_inv, div_eq_mul_inv] using hn₁
  refine ⟨n, hn₁', hn₂, ?_⟩
  have hI : P.N ^ (1 / 3 - 4 * params.nu) ≤
      (P.N * P.r e.left e.right 0 ^ 2 * e.initialScale ^ 2)⁻¹ := by
    have hden : P.N * P.r e.left e.right 0 ^ 2 * e.initialScale ^ 2 ≤
        P.N ^ (-(1 / 3 : ℝ) + 4 * params.nu) := by
      calc
        _ ≤ P.N * e.initialScale ^ 2 * e.initialScale ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hr.le hrq 2) hN.le) (sq_nonneg _)
        _ = P.N * e.initialScale ^ 4 := by ring
        _ ≤ P.N * (P.N ^ (-(1 / 3 : ℝ) + params.nu)) ^ (4 : ℕ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hslow 4) hN.le
        _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          conv_lhs => arg 1; rw [← Real.rpow_one P.N]
          rw [← Real.rpow_add hN]
          congr 1
          push_cast
          ring
    have h := inv_anti₀ (by positivity : 0 < P.N * P.r e.left e.right 0 ^ 2 * e.initialScale ^ 2) hden
    rwa [← Real.rpow_neg hN.le, show -(-(1 / 3 : ℝ) + 4 * params.nu) = 1 / 3 - 4 * params.nu by ring] at h
  have hscale := inv_anti₀ (mul_pos hA₀ hL) hlog
  rw [← Real.rpow_neg hN.le] at hscale
  refine (le_of_eq ?_).trans ((mul_le_mul hscale hI (Real.rpow_nonneg hN.le _)
    (by positivity)).trans (e.weightShell_initial_lower h0 hT hTbar hA₀ hN3 hn₁' hn₂))
  rw [← Real.rpow_add hN]
  congr 1
  ring

end LocalEdge

set_option maxHeartbeats 1200000 in
/-- Slow initial speeds force the neighbor bound of the fusion test, using
the actual initial shell and no strict weight-test occurrence. -/
theorem NoStrictPhysicalLocalTests.fuse_neighbors {k : ℕ} {P : GroupSystem k}
    {params : LocalTestParams} {T Tbar A₀ : ℝ} (h : NoStrictPhysicalLocalTests P params T Tbar A₀)
    (h0 : P.t₀ = 0) (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀) (hN3 : 3 ≤ P.N)
    (hlog : A₀ * Real.log P.N ≤ P.N ^ params.nu)
    (h4 : 4 ≤ P.N ^ (params.rho / 2 - 2 * params.nu)) :
    (∀ e : LocalEdge P, e.initialScale ≤ P.N ^ (-(1 / 3 : ℝ) + params.nu) →
      P.N ^ (1 / 3 - 5 * params.nu) ≤ (e.omega T Tbar A₀).real univ) ∧
    (∀ e : LocalEdge P, e.initialScale ≤ P.N ^ (-(1 / 3 : ℝ) + params.nu) →
      ∀ f : LocalEdge P, e.Adj f →
        (f.omega T Tbar A₀).real univ ≤ P.N ^ (1 / 3 - params.rho / 2)) ∧
    IsMatching LocalEdge.Adj {e : LocalEdge P | e.initialScale ≤ P.N ^ (-(1 / 3 : ℝ) + params.nu)} := by
  have hN := P.hN
  have hN1 : 1 < P.N := by linarith
  have hlam : params.lam < 1 / 3 - 5 * params.nu := by
    have h1 := params.hlam_lt
    have h2 := params.hnu_lt
    norm_num at h1
    linarith
  have hlower (e : LocalEdge P) (he : e.initialScale ≤ P.N ^ (-(1 / 3 : ℝ) + params.nu)) :
      P.N ^ (1 / 3 - 5 * params.nu) ≤ (e.omega T Tbar A₀).real univ := by
    obtain ⟨n, _, _, hn⟩ := e.slow_initial_shell_lower params h0 hT hTbar hA₀ hN3 hlog he
    exact hn.trans (ENNReal.toReal_mono (e.omega_finite h0 hT hN3) (measure_mono (subset_univ _)))
  have hnb (e : LocalEdge P) (he : e.initialScale ≤ P.N ^ (-(1 / 3 : ℝ) + params.nu))
      (f : LocalEdge P) (hef : e.Adj f) :
      (f.omega T Tbar A₀).real univ ≤ P.N ^ (1 / 3 - params.rho / 2) := by
    obtain ⟨n, hn₁, _, hn⟩ := e.slow_initial_shell_lower params h0 hT hTbar hA₀ hN3 hlog he
    have htest := h.weight e f hef n ((Real.rpow_lt_rpow_of_exponent_lt hN1 hlam).trans_le hn)
    have hd : 0 ≤ LocalEdge.dyadicScale n := by unfold LocalEdge.dyadicScale; positivity
    have hdz : LocalEdge.dyadicScale n ≤ 2 * P.N ^ (-(1 / 3 : ℝ) + params.nu) :=
      (by linarith only [hn₁] : LocalEdge.dyadicScale n ≤ 2 * e.initialScale).trans
        (mul_le_mul_of_nonneg_left he (by norm_num))
    refine (htest.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdz 2)
      (Real.rpow_nonneg hN.le _))).trans ?_
    have heq : P.N ^ (1 - params.rho) * (2 * P.N ^ (-(1 / 3 : ℝ) + params.nu)) ^ 2 =
        4 * P.N ^ (1 / 3 + 2 * params.nu - params.rho) := by
      rw [mul_pow, ← Real.rpow_natCast (P.N ^ (-(1 / 3 : ℝ) + params.nu)),
        ← Real.rpow_mul hN.le]
      rw [← mul_assoc, mul_comm (P.N ^ (1 - params.rho)), mul_assoc, ← Real.rpow_add hN]
      have hexp : 1 - params.rho + (-(1 / 3 : ℝ) + params.nu) * ((2 : ℕ) : ℝ) =
          1 / 3 + 2 * params.nu - params.rho := by norm_num; ring
      rw [hexp]
      norm_num
    rw [heq]
    exact (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN.le _)).trans_eq (by
      rw [← Real.rpow_add hN]; congr 1; ring)
  refine ⟨hlower, hnb, ?_⟩
  intro e he f hf hef
  exact (not_le_of_gt (Real.rpow_lt_rpow_of_exponent_lt hN1
    (by linarith [params.five_nu_lt_half_rho])) ((hlower f hf).trans (hnb e he f hef)))

/-- Use the pulse lower bound in the deflection test with the physical
weights and the initial-speed parametrization. -/
theorem NoStrictPhysicalLocalTests.angular_matching {k : ℕ} {P : GroupSystem k}
    {params : LocalTestParams} {T Tbar A₀ c_w : ℝ}
    (h : NoStrictPhysicalLocalTests P params T Tbar A₀)
    (hN : 1 < P.N) (hcw : P.N ^ (-params.chi) ≤ c_w)
    (profile : ∀ e : LocalEdge P, Option (PulseProfile P e.left e.right))
    (hq0_lo : ∀ e : LocalEdge P, P.N ^ (-(1 / 3 : ℝ)) ≤ e.initialScale)
    (hQ : ∀ e F, profile e = some F → F.Q = e.initialScale)
    (hmass : ∀ e F, profile e = some F → c_w * F.Wscale ≤ (e.omega T Tbar A₀).real univ) :
    (∀ e F, profile e = some F → P.N ^ (-params.chi) ≤ pulseTheta P.N F.p F.Q →
      ∀ f, e.Adj f → (f.omega T Tbar A₀).real univ ≤ P.N ^ params.lamStar) ∧
    IsMatching LocalEdge.Adj {e | ∃ F, profile e = some F ∧ P.N ^ (-params.chi) ≤ pulseTheta P.N F.p F.Q} ∧
    (∀ e F, profile e = some F → P.N ^ (-params.chi) ≤ pulseTheta P.N F.p F.Q →
      P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale →
      F.h ≤ P.N ^ (-3 * params.nu + params.chi)) := by
  let isolated (e : LocalEdge P) : Prop := ∃ F, profile e = some F
  let θ (e : LocalEdge P) : ℝ := (profile e).elim 0 fun F => pulseTheta P.N F.p F.Q
  have hθ e F (hF : profile e = some F) : θ e = pulseTheta P.N F.p F.Q := by
    simp only [θ, hF, Option.elim_some]
  have heq (e : LocalEdge P) (F : PulseProfile P e.left e.right) :
      P.N * F.Q ^ 2 * pulseTheta P.N F.p F.Q ^ 2 = F.Wscale := by
    unfold pulseTheta PulseProfile.Wscale pulseAmp
    have := P.hN.ne'
    have := F.hQ.ne'
    have := F.p_pos.ne'
    field_simp
  obtain ⟨hnb, hmatch, hwidth⟩ := proposition_2_4_local_b LocalEdge.Adj params hN hcw
    (fun e => (e.omega T Tbar A₀).real univ) LocalEdge.initialScale θ isolated hq0_lo
    (fun e ⟨F, hF⟩ => by rw [hθ e F hF, ← hQ e F hF, heq]; exact hmass e F hF)
    h.deflection
  refine ⟨?_, ?_, ?_⟩
  · intro e F hF hθ' f hef
    exact hnb e ⟨F, hF⟩ (by rwa [hθ e F hF]) f hef
  · intro e he f hf hef
    obtain ⟨E, hE, hθE⟩ := he
    obtain ⟨F, hF, hθF⟩ := hf
    exact hmatch e ⟨⟨E, hE⟩, by rwa [hθ e E hE]⟩ f ⟨⟨F, hF⟩, by rwa [hθ f F hF]⟩ hef
  · intro e F hF hθ' hq
    have h := hwidth e (by rwa [hθ e F hF]) hq
    rw [hθ e F hF, ← hQ e F hF] at h
    have he : (P.N * F.Q ^ 3 * pulseTheta P.N F.p F.Q)⁻¹ = F.h := by
      unfold PulseProfile.h pulseTheta
      have := P.hN.ne'
      have := F.hQ.ne'
      have := F.p_pos.ne'
      field_simp
    rwa [he] at h

namespace LocalEdge

variable {k : ℕ} {P : GroupSystem k}

private theorem inverseN_le_scale (e : LocalEdge P) (hN : 1 ≤ P.N) {t : ℝ}
    (ht : t ∈ P.J) : P.N⁻¹ ≤ P.qScale e.left e.right t := by
  have hN₀ := P.hN
  have hi : P.N⁻¹ ≤ 1 := (inv_le_one₀ hN₀).2 hN
  have hr : 0 < P.r e.left e.right t := P.hsep _ _ e.property.2.1 e.property.2.2 t ht
  unfold GroupSystem.qScale
  apply le_min hi
  have hs0 : 0 ≤ (Real.sqrt (P.N * P.r e.left e.right t))⁻¹ := by positivity
  have hv0 := norm_nonneg (P.vRel e.left e.right t)
  by_cases h : P.N⁻¹ ≤ P.r e.left e.right t
  · linarith only [h, hs0, hv0]
  · have hm : P.N * P.r e.left e.right t ≤ 1 := by
      simpa only [mul_inv_cancel₀ hN₀.ne'] using
        mul_le_mul_of_nonneg_left (le_of_not_ge h) hN₀.le
    have hroot : Real.sqrt (P.N * P.r e.left e.right t) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hm
    have hh : 1 ≤ (Real.sqrt (P.N * P.r e.left e.right t))⁻¹ :=
      (one_le_inv₀ (Real.sqrt_pos.2 (mul_pos hN₀ hr))).2 hroot
    linarith only [hi, hh, hr.le, hv0]

/-- There are at most logarithmically many occupied time shells, even
with the initial negative-time window. -/
theorem scaleWindow_cover (e : LocalEdge P) (h0 : P.t₀ = 0) (hN : 1 ≤ P.N) :
    (⋃ n ∈ Finset.range (⌈Real.logb 2 P.N⌉₊ + 1), e.scaleWindow n) = univ := by
  have hs : 0 ≤ P.t₁ := h0 ▸ P.ht
  apply eq_univ_of_forall
  intro t
  let s := min P.t₁ (max t 0)
  let q := P.qScale e.left e.right s
  have hts : s ∈ P.J := by
    rw [GroupSystem.J, h0]
    exact ⟨le_min hs (le_max_right ..), min_le_left ..⟩
  have hqlo : P.N⁻¹ ≤ q := e.inverseN_le_scale hN hts
  have hq0 : 0 < q := (inv_pos.mpr P.hN).trans_le hqlo
  have hq1 : q ≤ 1 := min_le_left ..
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := exists_dyadic_shell hq0 hq1
  have hqi : q⁻¹ ≤ P.N := (inv_anti₀ (inv_pos.mpr P.hN) hqlo).trans_eq (inv_inv _)
  have hlog : Real.logb 2 q⁻¹ ≤ Real.logb 2 P.N :=
    Real.logb_le_logb_of_le (by norm_num) (inv_pos.mpr hq0) hqi
  have hn : n ≤ ⌈Real.logb 2 P.N⌉₊ := by
    exact_mod_cast (hn₃.trans (hlog.trans (Nat.le_ceil _)))
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hn), ?_⟩⟩
  change dyadicScale n / 2 < q ∧ q ≤ dyadicScale n
  exact ⟨by simpa only [dyadicScale, pow_succ, mul_inv, div_eq_mul_inv] using hn₁, hn₂⟩

/-- Sum uniform shell bounds on either physical time measure across its
logarithmic shell cover. -/
theorem sum_scaleWindow_bound (e : LocalEdge P) (h0 : P.t₀ = 0) (hN : 1 ≤ P.N)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {A : ℝ}
    (hA : ∀ n, μ.real (e.scaleWindow n) ≤ A) :
    μ.real univ ≤ ((⌈Real.logb 2 P.N⌉₊ + 1 : ℕ) : ℝ) * A := by
  rw [← e.scaleWindow_cover h0 hN]
  exact (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun n _ => hA n).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))

end LocalEdge
namespace LocalEdge

variable {k : ℕ} {P : GroupSystem k}

theorem dStar_finite (e : LocalEdge P) {Tbar : ℝ} (h0 : P.t₀ = 0) :
    e.dStar Tbar univ ≠ ⊤ := by
  have hsep (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 < P.r e.left e.right t :=
    P.hsep _ _ e.property.2.1 e.property.2.2 t (by simpa only [h0] using ht)
  let F (t : ℝ) := (P.N * P.r e.left e.right t ^ 3)⁻¹
  have hr : ContinuousOn (P.r e.left e.right) (Icc 0 P.t₁) := by
    exact ((P.hx_cont e.left).sub (P.hx_cont e.right)).norm.mono (by rw [h0])
  have hf : ContinuousOn F (Icc 0 P.t₁) :=
    (continuousOn_const.mul (hr.pow 3)).inv₀ fun t ht => (mul_pos P.hN (pow_pos (hsep t ht) 3)).ne'
  have hi : IntegrableOn F (Ioc 0 P.t₁) :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (Ioc 0 P.t₁)] F :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
      dsimp [F]
      positivity [P.hN, hsep t (Ioc_subset_Icc_self ht)]
  rw [dStar, GroupSystem.pulseDStarMeasure, pulseTimeMeasure,
    add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hp]
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

/-- Isolation at a physical reference time, with the explicitly corrected
relative velocity. -/
def IsolatedAtSpeed {N : ℕ} {P : GroupSystem N} (e : LocalEdge P) (B : VlasovBackground)
    (ε : ℝ) : Prop :=
  ∃ u ∈ Icc 0 P.t₁, ∀ t ∈ Icc 0 P.t₁,
    ‖localPairCorrection B P e.left e.right t‖ ≤ ε * P.qScale e.left e.right u

end LocalEdge

set_option maxHeartbeats 1400000 in
/-- Apply the first three tests to the physical pulse measures. The only
dynamical premise is the smallness of the exterior primitive when all
incident weights at the scale are below the threshold. -/
theorem NoStrictFirstThree.classification {N : ℕ} {P : GroupSystem N}
    {params : LocalTestParams} {T Tbar A₀ ε : ℝ} {B : VlasovBackground}
    (h : NoStrictFirstThree P params T Tbar A₀)
    (h0 : P.t₀ = 0) (hT : 0 < T) (hN3 : 3 ≤ P.N) (hε : 0 ≤ ε)
    (hcountW : ((⌈Real.logb 2 P.N⌉₊ + 1 : ℕ) : ℝ) < P.N ^ params.lam)
    (hcountD : ((⌈Real.logb 2 P.N⌉₊ + 1 : ℕ) : ℝ) ≤ P.N ^ (params.a / 2))
    (htree : ∀ e f : LocalEdge P, e.Adj f →
      (e.omega T Tbar A₀).real univ * (f.omega T Tbar A₀).real univ ≤ P.N ^ (1 + params.deltaStar))
    (hprimitive : ∀ e : LocalEdge P, ∀ n : ℕ, (e.scaleWindow n).Nonempty →
      (∀ f : LocalEdge P, e.Adj f →
        (f.omega T Tbar A₀).real univ ≤ P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2) →
      ∀ t ∈ Icc 0 P.t₁,
        ‖localPairCorrection B P e.left e.right t‖ ≤ ε * (LocalEdge.dyadicScale n / 2)) :
    (∀ e : LocalEdge P, P.N ^ (2 * params.lam) ≤ (e.omega T Tbar A₀).real univ →
      e.IsolatedAtSpeed B ε) ∧
    (∀ e : LocalEdge P, e.IsolatedAtSpeed B ε ∨ (e.dStar Tbar).real univ ≤ P.N ^ (-params.a / 2) ∨
      ((e.omega T Tbar A₀).real univ ≤ P.N ^ (4 * params.sigma) ∧
        e.outsideMass T Tbar A₀ ≤ P.N ^ (-(1 / 1000 : ℝ)))) := by
  have hN := P.hN
  have hN1 : 1 < P.N := by linarith
  have hs : 0 ≤ P.t₁ := h0 ▸ P.ht
  have hnoniso (e : LocalEdge P) (he : ¬ e.IsolatedAtSpeed B ε)
      (n : ℕ) (hn : 0 < (e.omega T Tbar A₀).real (e.scaleWindow n) ∨
        0 < (e.dStar Tbar).real (e.scaleWindow n)) :
      ∃ f : LocalEdge P, e.Adj f ∧
        P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2 < (f.omega T Tbar A₀).real univ := by
    by_contra! hno
    have hne : (e.scaleWindow n).Nonempty := by
      by_contra hn'
      have he' := Set.not_nonempty_iff_eq_empty.mp hn'
      simp only [he', measureReal_empty, lt_self_iff_false, or_self] at hn
    obtain ⟨u, hu⟩ := hne
    let t₀ := min P.t₁ (max u 0)
    have ht₀ : t₀ ∈ Icc 0 P.t₁ := ⟨le_min hs (le_max_right ..), min_le_left ..⟩
    have hq : LocalEdge.dyadicScale n / 2 ≤ P.qScale e.left e.right t₀ :=
      (show LocalEdge.dyadicScale n / 2 < P.qScale e.left e.right t₀ from hu.1).le
    exact he ⟨t₀, ht₀, fun t ht =>
      (hprimitive e n ⟨u, hu⟩ hno t ht).trans (mul_le_mul_of_nonneg_left hq hε)⟩
  have hwSum (e : LocalEdge P)
      (he : ∀ n, (e.omega T Tbar A₀).real (e.scaleWindow n) ≤ P.N ^ params.lam) :
      (e.omega T Tbar A₀).real univ < P.N ^ params.lam * P.N ^ params.lam := by
    let : IsFiniteMeasure (e.omega T Tbar A₀) :=
      ⟨lt_top_iff_ne_top.2 (e.omega_finite h0 hT hN3)⟩
    exact (e.sum_scaleWindow_bound h0 hN1.le _ he).trans_lt
      (mul_lt_mul_of_pos_right hcountW (Real.rpow_pos_of_pos hN _))
  have hdHigh (e : LocalEdge P) (he : P.N ^ (-params.a / 2) < (e.dStar Tbar).real univ)
      (hsmall : ∀ n, LocalEdge.dyadicScale n ≤ P.N ^ (-params.sigma) →
        (e.dStar Tbar).real (e.scaleWindow n) ≤ P.N ^ (-params.a)) :
      ∃ n, 0 < (e.dStar Tbar).real (e.scaleWindow n) ∧
        P.N ^ (-params.sigma) < LocalEdge.dyadicScale n := by
    by_contra! hno
    have hbound (n : ℕ) : (e.dStar Tbar).real (e.scaleWindow n) ≤ P.N ^ (-params.a) := by
      by_cases hn : LocalEdge.dyadicScale n ≤ P.N ^ (-params.sigma)
      · exact hsmall n hn
      · by_contra! hgt
        exact hn (hno n ((Real.rpow_pos_of_pos hN _).trans hgt))
    let : IsFiniteMeasure (e.dStar Tbar) := ⟨lt_top_iff_ne_top.2 (e.dStar_finite h0)⟩
    have hsum := (e.sum_scaleWindow_bound h0 hN1.le _ hbound).trans
      (mul_le_mul_of_nonneg_right hcountD (Real.rpow_nonneg hN.le _))
    rw [← Real.rpow_add hN, show params.a / 2 + -params.a = -params.a / 2 by ring] at hsum
    exact (not_le_of_gt he) hsum
  obtain ⟨ha, hclass, _⟩ := proposition_2_4_local_a LocalEdge.Adj params hN1 le_rfl
    (fun e => (e.omega T Tbar A₀).real univ) (fun e => (e.dStar Tbar).real univ)
    (fun e => e.outsideMass T Tbar A₀) (fun _ => measureReal_nonneg)
    (fun e => e.IsolatedAtSpeed B ε) ℕ LocalEdge.dyadicScale
    (fun e n => (e.omega T Tbar A₀).real (e.scaleWindow n))
    (fun e n => (e.dStar Tbar).real (e.scaleWindow n)) hnoniso hwSum hdHigh htree
    (fun e f n hef => h.weight e f hef n) (fun e f n hef => h.slow e f hef n) h.spread
  exact ⟨ha, hclass⟩

theorem NoStrictPhysicalLocalTests.classification {N : ℕ} {P : GroupSystem N}
    {params : LocalTestParams} {T Tbar A₀ ε : ℝ} {B : VlasovBackground}
    (h : NoStrictPhysicalLocalTests P params T Tbar A₀)
    (h0 : P.t₀ = 0) (hT : 0 < T) (hN3 : 3 ≤ P.N) (hε : 0 ≤ ε)
    (hcountW : ((⌈Real.logb 2 P.N⌉₊ + 1 : ℕ) : ℝ) < P.N ^ params.lam)
    (hcountD : ((⌈Real.logb 2 P.N⌉₊ + 1 : ℕ) : ℝ) ≤ P.N ^ (params.a / 2))
    (htree : ∀ e f : LocalEdge P, e.Adj f →
      (e.omega T Tbar A₀).real univ * (f.omega T Tbar A₀).real univ ≤ P.N ^ (1 + params.deltaStar))
    (hprimitive : ∀ e : LocalEdge P, ∀ n : ℕ, (e.scaleWindow n).Nonempty →
      (∀ f : LocalEdge P, e.Adj f →
        (f.omega T Tbar A₀).real univ ≤ P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2) →
      ∀ t ∈ Icc 0 P.t₁,
        ‖localPairCorrection B P e.left e.right t‖ ≤ ε * (LocalEdge.dyadicScale n / 2)) :
    (∀ e : LocalEdge P, P.N ^ (2 * params.lam) ≤ (e.omega T Tbar A₀).real univ →
      e.IsolatedAtSpeed B ε) ∧
    (∀ e : LocalEdge P, e.IsolatedAtSpeed B ε ∨ (e.dStar Tbar).real univ ≤ P.N ^ (-params.a / 2) ∨
      ((e.omega T Tbar A₀).real univ ≤ P.N ^ (4 * params.sigma) ∧
        e.outsideMass T Tbar A₀ ≤ P.N ^ (-(1 / 1000 : ℝ)))) := by
  exact NoStrictFirstThree.classification ⟨h.weight,h.slow,h.spread⟩ h0 hT hN3 hε
    hcountW hcountD htree hprimitive

namespace LocalEdge

variable {k : ℕ} {P : GroupSystem k}

/-- Clipping the central pulse window to the extended time interval loses
no mass beyond the pulse tail. -/
theorem centralMass_ge_total_sub_tail (e : LocalEdge P) {T Tbar A₀ τ D : ℝ}
    (h0 : P.t₀ = 0) (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀) (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) :
    (e.omega T Tbar A₀).real univ - (e.omega T Tbar A₀).real {t | D < |t - τ|} ≤
      (e.omega T Tbar A₀).real ({t | |t - τ| ≤ D} ∩ Icc (-Tbar) T) := by
  let μ := e.omega T Tbar A₀
  let J := Icc (-Tbar) T
  let W := {t | |t - τ| ≤ D} ∩ J
  let U := {t | D < |t - τ|}
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 (e.omega_finite h0 hT hN3)⟩
  have hJ : MeasurableSet J := measurableSet_Icc
  have hW : MeasurableSet W :=
    (measurableSet_le (continuous_id.sub continuous_const).abs.measurable measurable_const).inter hJ
  have hsupport : μ.real Jᶜ = 0 := by
    have hsep (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 < P.r e.left e.right t :=
      P.hsep _ _ e.property.2.1 e.property.2.2 t (by simpa only [h0] using ht)
    let b := P.pulseInitialWindow e.left e.right Tbar
    have hb : b ≤ Tbar := min_le_left ..
    have hneg : Jᶜ ∩ Icc (-b) 0 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, ht'⟩
      exact ht ⟨(neg_le_neg hb).trans ht'.1, ht'.2.trans hT.le⟩
    have hpos : Jᶜ ∩ Ioc 0 P.t₁ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, ht'⟩
      exact ht ⟨by linarith [ht'.1, hTbar], ht'.2.trans hsT⟩
    have hS : 0 ≤ (A₀ * Real.log P.N)⁻¹ := by positivity [log_pos_of_three_le hN3]
    change (P.pulseWeightMeasure e.left e.right T Tbar A₀).real Jᶜ = 0
    rw [Measure.real, GroupSystem.pulseWeightMeasure, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hS, ← Measure.real,
      pulseTimeMeasure_real_apply hJ.compl
        (fun t ht => P.pulseWeightDensity_nonneg _ _ ht hsep hT hN3)
        (P.pulseWeightDensity_continuousOn _ _ h0 e.property.2 hsep T),
      hneg, hpos, measureReal_empty, setIntegral_empty]
    ring
  have hsub : Wᶜ ⊆ U ∪ Jᶜ := by
    intro t ht
    by_cases htJ : t ∈ J
    · left
      change D < |t - τ|
      exact lt_of_not_ge (fun h => ht ⟨h, htJ⟩)
    · exact Or.inr htJ
  have hrest := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  rw [hsupport, add_zero] at hrest
  have hsum := measureReal_add_measureReal_compl (μ := μ) hW
  change μ.real univ - μ.real U ≤ μ.real W
  linarith only [hrest, hsum]

end LocalEdge
set_option maxHeartbeats 1000000 in
/-- Apply the interval test with the mass margin supplied by the actual
pulse tail at radius Hν/4. -/
theorem NoStrictPhysicalLocalTests.angularWindow_from_pulse {k : ℕ} {P : GroupSystem k}
    {params : LocalTestParams} {T Tbar A₀ : ℝ}
    (h : NoStrictPhysicalLocalTests P params T Tbar A₀) (e : LocalEdge P)
    (F : PulseProfile P e.left e.right)
    (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀) (hN3 : 3 ≤ P.N)
    (hsT : P.t₁ ≤ T) (hq : P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale)
    (hwidth : F.h ≤ P.N ^ (-params.nu) / 4) :
    let H := P.N ^ (-params.nu)
    let M := (H / 4) / F.h
    let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let Cinit := (F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2
    let Csing := F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)
    let tail := (Cinit / K + Csing) * (M ^ 2)⁻¹ +
      (2 / T) * (2 / F.c ^ 2) / K * Real.log P.N * (F.p * F.Q)
    P.N ^ (1 - 4 * params.chi) * e.initialScale ^ 2 <
      (1 - tail) * P.totalWeight e.left e.right T A₀ →
    (∑ f ∈ e.neighbors, f.localD ({t | |t - F.tau| ≤ H / 4} ∩ Icc (-Tbar) T)) ≤
      P.N ^ (-10 * params.chi) := by
  dsimp only
  let H := P.N ^ (-params.nu)
  let M := (H / 4) / F.h
  let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
  let Cinit := (F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2
  let Csing := F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)
  let tail := (Cinit / K + Csing) * (M ^ 2)⁻¹ +
    (2 / T) * (2 / F.c ^ 2) / K * Real.log P.N * (F.p * F.Q)
  intro hmargin
  have hM : 1 ≤ M := (le_div_iff₀ F.h_pos).2 (by simpa only [one_mul] using hwidth)
  have hMeq : M * F.h = H / 4 := div_mul_cancel₀ _ F.h_pos.ne'
  have ht : (e.omega T Tbar A₀).real {t | H / 4 < |t - F.tau|} ≤
      tail * P.totalWeight e.left e.right T A₀ := by
    have ht := F.weightMeasure_tail hT hTbar hA₀ hN3 hsT hM
    change (P.pulseWeightMeasure e.left e.right T Tbar A₀).real
      {t | M * F.h < |t - F.tau|} ≤ tail * P.totalWeight e.left e.right T A₀ at ht
    rwa [hMeq] at ht
  have htau : F.tau ∈ Icc 0 T := ⟨F.htau.1, F.htau.2.trans hsT⟩
  refine h.angularWindow_bound hTbar e htau hq ?_
  have hw := P.pulseWeightMeasure_real_univ e.left e.right F.h0 F.hsim F.hsep hT hTbar hA₀ hN3 hsT
  have hmass := e.centralMass_ge_total_sub_tail F.h0 hT hTbar hA₀ hN3 hsT (D := H / 4) (τ := F.tau)
  change (e.omega T Tbar A₀).real univ = P.totalWeight e.left e.right T A₀ at hw
  rw [hw] at hmass
  change _ < (e.omega T Tbar A₀).real ({t | |t - F.tau| ≤ H / 4} ∩ Icc (-Tbar) T)
  change _ < (1 - tail) * P.totalWeight e.left e.right T A₀ at hmargin
  linarith only [ht, hmass, hmargin]

end CoulombR3.Section2
