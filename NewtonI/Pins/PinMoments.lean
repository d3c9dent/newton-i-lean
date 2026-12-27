import NewtonI.Occupation.Passage
import NewtonI.Dressed.Regular
import NewtonI.Physical.Uniform
import NewtonI.Secant.Kernel
import NewtonI.Pins.Exceptions
import NewtonI.Pins.Scales

/-!
# Section 6.2: first moment bounds at the measurements (`l:pinmoments`)

This file starts the Newton-I formalization of `l:pinmoments`:

* `kernel_le_self` is the arithmetic--geometric mean reduction
  `k_e(t) ≤ 4 (D_e(t) + D̃_e(t))` for the two-history secant kernel.
* `kernel_moment_le` integrates that pointwise bound.
* `arc_moment` transports the single-passage first moment
  `∫ |t-τ_e| D_e ≤ 3456002 min(θ_e, 1+log θ_e)` from `p:local`.
* `star_mul_width_le` is `h_e D_e^* ≤ K θ_e` for an isolated edge.
* `single_copy_moment_isolated` proves the off-matching isolated case
  `∫ |t-π_e| D_e ≤ (3456002 + K N^{d₂}) N^{-χ}`.
* `two_copy_moment_isolated` takes the arithmetic--geometric mean and
  turns it into the corresponding bound for `k_e`.
* `star_le_weight` and `star_le_Z_weight` give `D_e^* ≤ C w_e` for
  isolated and general edges; `single_copy_moment_of_star_le` and
  `two_copy_moment_of_star_le` are the small-weight / weak-type case.
* `single_copy_moment_recent` and `two_copy_moment_recent` are the recent
  case, using the window of radius `Δ₀` and the tail `R_e ≤ N^{-1/1000}`.
* `single_copy_moment_off_angle` assembles the isolated, weak-type and
  recent cases under `¬ R.G.angle R.L e` (the formal matching predicate);
  `two_copy_moment_off_angle` gives the two-history bound with the common
  explicit upper bound `offAngleMomentBound`.

* `U_subset_window`, `D_mono`, `totalD_mono` and `adjacent_kernel_sum_le`
  give the on-matching adjacent-term estimate
  `∑_{f∼e}∫_{U_e} k_f ≤ 4(N^{-10χ_R}+N^{-10χ_S})` from `angular_window`.
* `Q_lower_of_not_fuse` gives `Q_e > N^{-1/3+ν}` for non-fused edges;
  `center_le_H8` and `eventually_center_H8` turn the admissible centre
  bound `|π-τ_e| ≤ N^{d₂}h_e` into the `H_ν/8` bound required for
  `U_subset_window`.

* `eventually_offAngleMomentBound_le` absorbs all four terms of
  `offAngleMomentBound` into `N^{-χ/2}` for all sufficiently large `N`.

Still to do for the full statement of `l:pinmoments`: turn the single-copy
absorption into the exact constant-free two-copy `N^{-χ/2}` statement,
finish the on-matching bounds `eq:matchpin` (total moment and tail), the
removed-edge bounds `it:pinremoved`, and the synchronized-chord path moment
`eq:syncmoment`.
-/

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 1200000
open Pair Weights Particles Prefix Passage CoulombR3.Section2 NewtonI.Occupation
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A) {e : Edge A.n}

/-! ### Arithmetic--geometric mean for the two-history kernel -/

private lemma kernel_alg {N x y : ℝ} (hN : 0 < N) (hx : 0 < x) (hy : 0 < y) :
    2 * (x⁻¹ * (N⁻¹ * (y^2)⁻¹) + y⁻¹ * (N⁻¹ * (x^2)⁻¹))
      ≤ 4 * (N⁻¹ * (x^3)⁻¹ + N⁻¹ * (y^3)⁻¹) := by
  have hxinv : 0 < x⁻¹ := inv_pos.mpr hx
  have hyinv : 0 < y⁻¹ := inv_pos.mpr hy
  have key : x⁻¹ * (y⁻¹)^2 + y⁻¹ * (x⁻¹)^2 ≤ 2*((x⁻¹)^3 + (y⁻¹)^3) := by
    nlinarith [sq_nonneg (x⁻¹ - y⁻¹), sq_nonneg (x⁻¹ + y⁻¹), mul_pos hxinv hyinv]
  have hNinv : 0 ≤ N⁻¹ := inv_nonneg.mpr hN.le
  have h1 : N⁻¹ * (x⁻¹ * (y⁻¹)^2 + y⁻¹ * (x⁻¹)^2)
      ≤ N⁻¹ * (2*((x⁻¹)^3 + (y⁻¹)^3)) := mul_le_mul_of_nonneg_left key hNinv
  have h2 : 2 * (N⁻¹ * (x⁻¹ * (y⁻¹)^2 + y⁻¹ * (x⁻¹)^2))
      ≤ 4 * (N⁻¹ * ((x⁻¹)^3 + (y⁻¹)^3)) := by linarith
  convert h2 using 1 <;> field_simp

/-- The arithmetic--geometric mean inequality in the proof of
`l:pinmoments`: the two-history kernel is bounded by the sum of the two
single-copy `D`-densities. -/
lemma kernel_le_self (S : Trial A) {t : ℝ}
    (htR : t ∈ (R.G.path e).J) (htS : t ∈ (S.G.path e).J) :
    R.kernel S e e t ≤ 4 * ((R.G.path e).D t + (S.G.path e).D t) := by
  rw [R.kernel_eq]
  have hx : 0 < (R.G.path e).r t := (R.G.path e).rad t htR
  have hy : 0 < (S.G.path e).r t := (S.G.path e).rad t htS
  have hN : R.N = S.N := rfl
  have hRi : (R.G.path e).i t = R.N⁻¹ * (((R.G.path e).r t)^2)⁻¹ := rfl
  have hSi : (S.G.path e).i t = S.N⁻¹ * (((S.G.path e).r t)^2)⁻¹ := rfl
  have hRD : (R.G.path e).D t = R.N⁻¹ * (((R.G.path e).r t)^3)⁻¹ := rfl
  have hSD : (S.G.path e).D t = S.N⁻¹ * (((S.G.path e).r t)^3)⁻¹ := rfl
  rw [hRi, hSi, hRD, hSD, hN]
  have hxinv : R.invR e t = ((R.G.path e).r t)⁻¹ := rfl
  have hyinv : S.invR e t = ((S.G.path e).r t)⁻¹ := rfl
  rw [hxinv, hyinv]
  exact kernel_alg R.nn hx hy

/-- Integrated form of `kernel_le_self`. -/
lemma kernel_moment_le (S : Trial A) (π : ℝ) {J : Set ℝ}
    (hJmeas : MeasurableSet J) (hJcompact : IsCompact J)
    (hJR : J ⊆ R.P.J) (hJS : J ⊆ S.P.J) :
    (∫ t in J, |t - π| * R.kernel S e e t) ≤
      4 * ((∫ t in J, |t - π| * (R.G.path e).D t) +
        (∫ t in J, |t - π| * (S.G.path e).D t)) := by
  have hcont_abs : ContinuousOn (fun t : ℝ => |t - π|) J :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
  have hleft : IntegrableOn (fun t => |t - π| * R.kernel S e e t) J := by
    have h := (R.kernel_int S e e hJR hJS).mul_continuousOn hcont_abs hJcompact
    simpa [mul_comm] using h
  have hcontD : ContinuousOn (fun t : ℝ => |t - π| * (R.G.path e).D t) (R.G.path e).J :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn.mono (subset_univ _)).mul (R.G.path e).cD
  have hcontDS : ContinuousOn (fun t : ℝ => |t - π| * (S.G.path e).D t) (S.G.path e).J :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn.mono (subset_univ _)).mul (S.G.path e).cD
  have hDR : IntegrableOn (fun t => |t - π| * (R.G.path e).D t) J :=
    (R.G.path e).interval hJR hcontD
  have hDS : IntegrableOn (fun t => |t - π| * (S.G.path e).D t) J :=
    (S.G.path e).interval hJS hcontDS
  have hmono : ∀ t ∈ J, |t - π| * R.kernel S e e t ≤
      4 * (|t - π| * (R.G.path e).D t + |t - π| * (S.G.path e).D t) := by
    intro t ht
    have hR : t ∈ (R.G.path e).J := hJR ht
    have hS : t ∈ (S.G.path e).J := hJS ht
    have hk := kernel_le_self (R:=R) (e:=e) S hR hS
    have hnn : 0 ≤ |t - π| := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hk hnn]
  have hRHS : IntegrableOn (fun t => 4 * (|t - π| * (R.G.path e).D t +
      |t - π| * (S.G.path e).D t)) J := (hDR.add hDS).const_mul 4
  have hle := setIntegral_mono_on hleft hRHS hJmeas hmono
  calc (∫ t in J, |t - π| * R.kernel S e e t)
      ≤ ∫ t in J, 4 * (|t - π| * (R.G.path e).D t + |t - π| * (S.G.path e).D t) := hle
    _ = 4 * ((∫ t in J, |t - π| * (R.G.path e).D t) +
        (∫ t in J, |t - π| * (S.G.path e).D t)) := by
          rw [integral_const_mul, integral_add hDR hDS]

/-! ### Single-copy moment bounds -/

/-- First moment of the passage density, from `p:local` and the
isolated-passage bounds.  This is the `∫ |t-τ_e| D_e` estimate of
`l:pinmoments` in one history. -/
lemma arc_moment (s : R.Stopped) (h : R.passing e) :
    (∫ t in (0:ℝ)..(R.G.path e).s, |t - R.G.τ e| * (R.G.path e).D t) ≤
      3456002 * min (R.G.θ e) (1 + max 0 (Real.log (R.G.θ e))) := by
  obtain ⟨E', hw, hpb⟩ := R.pulse s h
  have hmom := hpb.moment
  rw [R.arc_theta] at hmom
  have hD : (R.arc s h).D = ((R.arc s h).pulse R.P.a).D := by funext t; rfl
  have hint : (∫ t in (0:ℝ)..(R.arc s h).s, |t - (R.arc s h).τ| * (R.arc s h).D t)
      = (∫ t in (0:ℝ)..(R.G.path e).s, |t - R.G.τ e| * (R.G.path e).D t) := by
    rw [hD, R.signal s h]; rfl
  rw [← hint]
  exact hmom

/-- `h_e D_e^* ≤ K θ_e` for an isolated edge, from the `Shape` profile
of `p:local`. -/
lemma star_mul_width_le (s : R.Stopped) (hi : R.G.isolated R.L e) :
    R.G.h e * R.G.star e ≤ R.K * R.G.θ e := by
  have hshape := (R.sizes s).profiles e hi
  have hD := hshape.D
  have hA : R.G.h e * (R.G.Q e * R.G.A e) = R.G.θ e := by
    unfold Local.Edges.h Local.Edges.A Local.Edges.θ
    have hp := R.G.pp e
    have hqq := R.G.QQ e
    have hN := R.nn
    field_simp
  calc R.G.h e * R.G.star e
      ≤ R.G.h e * (R.K * R.G.Q e * R.G.A e) :=
        mul_le_mul_of_nonneg_left hD (le_of_lt (R.G.hh e))
      _ = R.K * (R.G.h e * (R.G.Q e * R.G.A e)) := by ring
      _ = R.K * R.G.θ e := by rw [hA]

/-- The positive-time part of the `dStar` mass dominates the integral of
its density over any measurable subset of the passage interval. -/
lemma integral_D_le_star {J : Set ℝ} (hJ : J ⊆ (R.G.path e).J) :
    (∫ t in J, (R.G.path e).D t) ≤ R.G.star e := by
  let Y := R.G.path e
  change (∫ t in J, Y.D t) ≤ Y.dStar.mass
  have hnull : volume (J \ (J ∩ Ioc 0 Y.s)) = 0 := by
    apply measure_mono_null _ (show volume ({0} : Set ℝ) = 0 by simp)
    intro t ht
    have htJ : t ∈ J := ht.1
    have hnot : t ∉ J ∩ Ioc 0 Y.s := ht.2
    have hJt := hJ htJ
    by_contra hne
    have hpos : 0 < t := lt_of_le_of_ne hJt.1 (Ne.symm hne)
    exact hnot ⟨htJ, hpos, hJt.2⟩
  have hst : J =ᵐ[volume] (J ∩ Ioc 0 Y.s) := by
    rw [ae_eq_set]
    constructor
    · exact hnull
    · have : (J ∩ Ioc 0 Y.s) \ J = ∅ := by ext t; simp; tauto
      simp [this]
  have hle : (∫ t in J, Y.D t) ≤ Y.dStar.pos := by
    rw [Density.pos]
    rw [setIntegral_congr_set hst]
    rw [intervalIntegral.integral_of_le Y.origin]
    apply setIntegral_mono_set (Y.interval Ioc_subset_Icc_self Y.cD)
      (hf := ?_) (hst := ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact Y.D_nn (Ioc_subset_Icc_self hx)
    · exact Eventually.of_forall (fun x hx => hx.2)
  exact le_trans hle (Y.dStar.pos_le Y.origin Y.dd)

/-- The density integral over `A` is bounded by the `dStar` mass of any
measurable superset of `A`. -/
lemma setIntegral_D_le_dStar {A' B : Set ℝ}
    (hA : A' ⊆ Ioc 0 (R.G.path e).s) (hAB : A' ⊆ B) (hB : MeasurableSet B) :
    (∫ t in A', (R.G.path e).D t) ≤ (R.G.path e).dStar.μ.real B := by
  let Y := R.G.path e
  have hint : IntegrableOn Y.D (B ∩ Ioc 0 Y.s) :=
    Y.interval (E := B ∩ Ioc 0 Y.s) (h := fun t ht => Ioc_subset_Icc_self ht.2) Y.cD
  have hmono : (∫ t in A', Y.D t) ≤ (∫ t in B ∩ Ioc 0 Y.s, Y.D t) := by
    apply setIntegral_mono_set hint (hf := ?_) (hst := ?_)
    · filter_upwards [ae_restrict_mem (hB.inter measurableSet_Ioc)] with x hx
      exact Y.D_nn (Ioc_subset_Icc_self hx.2)
    · exact Eventually.of_forall (fun x hx => ⟨hAB hx, hA hx⟩)
  have happly := Y.dStar.apply hB Y.dd
  have hfirst : 0 ≤ Y.dStar.init / Y.d * volume.real (B ∩ Icc (-Y.d) 0) := by
    have hvol : 0 ≤ volume.real (B ∩ Icc (-Y.d) 0) := measureReal_nonneg
    exact mul_nonneg (div_nonneg Y.dStar.nn Y.dd.le) hvol
  have hμ : Y.dStar.μ.real B =
      Y.dStar.init / Y.d * volume.real (B ∩ Icc (-Y.d) 0) +
        ∫ t in B ∩ Ioc 0 Y.s, Y.D t := happly
  linarith

/-- The `dStar` mass of an isolated passing edge is bounded by a constant
multiple of its enhanced weight, using the upper height bound of
`l:pulse` and the base comparison of `p:local`. -/
lemma star_le_weight (s : R.Stopped) (h : R.passing e) :
    R.G.star e ≤ 1728003 * R.K * R.G.w e := by
  obtain ⟨E', hw, hpb⟩ := R.pulse s h
  have hshape := (R.sizes s).profiles e h.1
  have hbase := hshape.base
  have hq : R.G.Q e ≤ 1 := (R.G.path e).scale_upper 0 (R.G.path e).zero
  have hstar : R.G.star e = ((R.arc s h).pulse R.P.a).dStar.mass := by
    rw [R.signal s h]
  have hA : (R.arc s h).A = R.G.A e := by
    unfold Arc.A Local.Edges.A
    rw [R.arc_Q]
    have hp : (R.arc s h).p = R.G.p e := by
      change ((R.arc s h).pulse R.P.a).r (R.arc s h).τ = (R.G.path e).r (R.G.τ e)
      rw [R.signal s h]; rfl
    rw [hp]
    have hn : (R.arc s h).m = R.N⁻¹ := rfl
    rw [hn]
    have hN : R.G.N = R.N := rfl
    rw [hN]
    field_simp
  have hupper := hpb.heights.2.1
  rw [R.arc_Q, hA] at hupper
  have hupper' : R.G.star e ≤ 1728003 * R.G.Q e * R.G.A e := by
    rwa [hstar]
  have hK : 0 ≤ R.K := by
    unfold Trial.K Local.Edges.common
    have : 0 ≤ R.C := by linarith [R.high]
    positivity
  have hQ := R.G.QQ e
  have hwpos := R.G.ww e
  calc R.G.star e
      ≤ 1728003 * R.G.Q e * R.G.A e := hupper'
    _ ≤ 1728003 * R.G.Q e * (R.K * R.G.w e) := by gcongr
    _ ≤ 1728003 * R.K * R.G.w e := by
        have hKw : 0 ≤ R.K * R.G.w e := mul_nonneg hK hwpos.le
        have hle : R.G.Q e * (R.K * R.G.w e) ≤ R.K * R.G.w e := by
          nlinarith [hq, hKw]
        have := mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 1728003)
        ring_nf at this ⊢
        exact this

/-- General density-to-mass bound `D_e^* ≤ A₀ L w_e`, valid for every
edge and used for small weights and for recent-type edges. -/
lemma star_le_Z_weight :
    R.G.star e ≤ (R.G.path e).Z * R.G.w e := by
  let P := R.G.path e
  let E := R.G.extra e
  have hq : ∀ t ∈ (Set.univ : Set ℝ) ∩ Icc (-P.d) P.s, P.qHat t ≤ 1 := by
    intro t ht
    rw [Pulse.qHat]
    have h0 : 0 ≤ max t 0 := le_max_right _ _
    have h1 : max t 0 ≤ P.s := (max_le_iff).mpr ⟨ht.2.2, P.origin⟩
    exact P.scale_upper _ ⟨h0, h1⟩
  have h := E.dStar_bound (A := Set.univ) MeasurableSet.univ (by norm_num : (0:ℝ) ≤ 1) hq
  simpa [P, E, Local.Edges.star, Local.Edges.w, Pulse.dStar, Density.mass] using h

/-- Under `R.q = qChoice`, the trial's local test parameters are exactly
the background's test parameters. -/
lemma L_eq (bg : Background) {err : ℝ} (herr : 0 < err)
    (hq : R.q = qChoice bg err herr) : R.L = testParams bg := by
  simp [Trial.L, hq, qChoice, settings]

lemma L_a_eq (bg : Background) {err : ℝ} (herr : 0 < err)
    (hq : R.q = qChoice bg err herr) : R.L.a = lam bg / 1000000 := by
  rw [L_eq R bg herr hq, LocalTestParams.a_eq, testParams]

lemma L_sigma_eq (bg : Background) {err : ℝ} (herr : 0 < err)
    (hq : R.q = qChoice bg err herr) : R.L.sigma = lam bg / 100 := by
  rw [L_eq R bg herr hq]
  simp [testParams, LocalTestParams.sigma]

lemma L_chi_eq (bg : Background) {err : ℝ} (herr : 0 < err)
    (hq : R.q = qChoice bg err herr) : R.L.chi = chiMin bg := by
  rw [L_eq R bg herr hq]
  simp [testParams, LocalTestParams.chi, chiMin]

/-- The cycle constant `K = 288 C^13` is controlled by the pin-budget:
if `R.q = qChoice`, then `K ≤ 288 N^{d₂/4}`. -/
lemma K_le_pow (bg : Background) {err : ℝ} (herr : 0 < err) {n : ℕ}
    (hm : Matches bg A n) (hq : R.q = qChoice bg err herr) :
    R.K ≤ 288 * R.N ^ (d2 bg / 4) := by
  have hb : R.q.b A.n = R.N ^ (kappa bg err) := by
    rw [hq]
    change (A.n : ℝ) ^ (qChoice bg err herr).κ = R.N ^ (kappa bg err)
    rw [show R.N = (A.n : ℝ) from rfl]
    simp [qChoice, settings]
  have hC : (R.C : ℝ) = R.N ^ (kappa bg err * (Settings.power bg.p : ℝ)) := by
    unfold Trial.C
    change (R.q.b A.n) ^ (Settings.power (Prefix.profilePower A)) =
      R.N ^ (kappa bg err * (Settings.power bg.p : ℝ))
    have hp : Prefix.profilePower A = bg.p := matches_profile hm
    rw [hb, hp]
    rw [← Real.rpow_natCast (R.N ^ (kappa bg err)) (Settings.power bg.p),
      ← Real.rpow_mul R.nn.le, mul_comm]
  have hK : R.K = 288 * (R.C : ℝ)^13 := rfl
  rw [hK, hC]
  have hbud := kappa_pin_budget bg herr
  have hN : 1 ≤ R.N := R.one
  have hexp : 13 * (kappa bg err * (Settings.power bg.p : ℝ)) ≤ d2 bg / 4 := by
    have := hbud
    ring_nf at this ⊢
    linarith
  have : (R.N ^ (kappa bg err * (Settings.power bg.p : ℝ)))^13 =
      R.N ^ (13 * (kappa bg err * (Settings.power bg.p : ℝ))) := by
    rw [← Real.rpow_natCast (R.N ^ (kappa bg err * (Settings.power bg.p : ℝ))) 13,
      ← Real.rpow_mul R.nn.le, mul_comm]
    congr 1
  rw [this]
  have hle := Real.rpow_le_rpow_of_exponent_le hN hexp
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

/-- If the `dStar` mass is small, the first moment about any time `π` in
the positive prefix is at most `s * dStar`.  This is the small-weight /
weak-type alternative in `l:pinmoments`(a). -/
lemma single_copy_moment_of_star_le {π : ℝ} {J : Set ℝ}
    (hJm : MeasurableSet J) (hJ : J ⊆ Ioc 0 R.P.s)
    (hπ0 : 0 ≤ π) (hπs : π ≤ R.P.s) {ε : ℝ}
    (hε : R.G.star e ≤ ε) :
    (∫ t in J, |t - π| * (R.G.path e).D t) ≤ R.P.s * ε := by
  let Y := R.G.path e
  have hJY : J ⊆ Y.J := fun t ht => Ioc_subset_Icc_self (hJ ht)
  have hcontY : ContinuousOn (fun t : ℝ => |t - π| * Y.D t) Y.J :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn.mono (subset_univ _)).mul Y.cD
  have hint : IntegrableOn (fun t => |t - π| * Y.D t) J := Y.interval hJY hcontY
  have hintD : IntegrableOn Y.D J := Y.interval hJY Y.cD
  have hbound : ∀ t ∈ J, |t - π| * Y.D t ≤ R.P.s * Y.D t := by
    intro t ht
    have ht0 : 0 ≤ t := (hJ ht).1.le
    have hts : t ≤ R.P.s := (hJ ht).2
    have habs : |t - π| ≤ R.P.s := by
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_right habs (Y.D_nn (hJY ht))
  have hle := setIntegral_mono_on hint (hintD.const_mul _) hJm hbound
  rw [integral_const_mul] at hle
  have hDle : (∫ t in J, Y.D t) ≤ R.G.star e := integral_D_le_star (R:=R) (e:=e) hJY
  have hs0 : 0 ≤ R.P.s := R.P.origin
  calc (∫ t in J, |t - π| * Y.D t)
      ≤ R.P.s * (∫ t in J, Y.D t) := hle
    _ ≤ R.P.s * R.G.star e := mul_le_mul_of_nonneg_left hDle hs0
    _ ≤ R.P.s * ε := mul_le_mul_of_nonneg_left hε hs0

/-- The off-matching isolated estimate of `l:pinmoments` in one history:
if `|π-τ_e| ≤ N^{d₂} h_e` and `θ_e ≤ N^{-χ}`, then the first moment about
the measurement time is at most `(3456002 + K N^{d₂}) N^{-χ}`. -/
lemma single_copy_moment_isolated (s : R.Stopped) (hp : R.passing e)
    {π : ℝ} {J : Set ℝ} (hJm : MeasurableSet J) (hJ : J ⊆ Ioc 0 R.P.s)
    {d₂ χ : ℝ}
    (hπ : |π - R.G.τ e| ≤ R.N ^ d₂ * R.G.h e)
    (hχ : R.G.θ e ≤ R.N ^ (-χ)) :
    (∫ t in J, |t - π| * (R.G.path e).D t) ≤
      (3456002 + R.K * R.N ^ d₂) * R.N ^ (-χ) := by
  let Y := R.G.path e
  have hJY : J ⊆ Y.J := fun t ht => Ioc_subset_Icc_self (hJ ht)
  have hcontY : ContinuousOn (fun t : ℝ => |t - π| * Y.D t) Y.J :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn.mono (subset_univ _)).mul Y.cD
  have hcont2Y : ContinuousOn (fun t : ℝ => |t - R.G.τ e| * Y.D t) Y.J :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn.mono (subset_univ _)).mul Y.cD
  have hint1 : IntegrableOn (fun t => |t - π| * Y.D t) J := Y.interval hJY hcontY
  have hint2 : IntegrableOn (fun t => |t - R.G.τ e| * Y.D t) J := Y.interval hJY hcont2Y
  have hint3 : IntegrableOn Y.D J := Y.interval hJY Y.cD
  have hDnn : ∀ t ∈ J, 0 ≤ Y.D t := fun t ht => Y.D_nn (hJY ht)
  have hpoint : ∀ t ∈ J, |t - π| * Y.D t ≤
      |t - R.G.τ e| * Y.D t + |π - R.G.τ e| * Y.D t := by
    intro t ht
    have htri : |t - π| ≤ |t - R.G.τ e| + |R.G.τ e - π| := abs_sub_le _ _ _
    have hpi : |R.G.τ e - π| = |π - R.G.τ e| := abs_sub_comm _ _
    nlinarith [hDnn t ht, htri, hpi]
  have hRHS : IntegrableOn (fun t => |t - R.G.τ e| * Y.D t + |π - R.G.τ e| * Y.D t) J :=
    hint2.add (hint3.const_mul _)
  have hsplit := setIntegral_mono_on hint1 hRHS hJm hpoint
  rw [integral_add hint2 (hint3.const_mul _), integral_const_mul] at hsplit
  have hDle : (∫ t in J, Y.D t) ≤ R.G.star e := integral_D_le_star (R:=R) (e:=e) hJY
  have hshift : |π - R.G.τ e| * R.G.star e ≤ R.K * R.N ^ d₂ * R.G.θ e := by
    have hstar_nn : 0 ≤ R.G.star e := by
      change 0 ≤ Y.dStar.μ.real univ
      exact measureReal_nonneg
    calc |π - R.G.τ e| * R.G.star e
        ≤ (R.N ^ d₂ * R.G.h e) * R.G.star e :=
          mul_le_mul_of_nonneg_right hπ hstar_nn
      _ = R.N ^ d₂ * (R.G.h e * R.G.star e) := by ring
      _ ≤ R.N ^ d₂ * (R.K * R.G.θ e) :=
          mul_le_mul_of_nonneg_left (star_mul_width_le R s hp.1)
            (Real.rpow_nonneg R.nn.le _)
      _ = R.K * R.N ^ d₂ * R.G.θ e := by ring
  have hintI : IntegrableOn (fun t => |t - R.G.τ e| * Y.D t) (Ioc 0 Y.s) :=
    Y.interval Ioc_subset_Icc_self hcont2Y
  have hmono1 : (∫ t in J, |t - R.G.τ e| * Y.D t) ≤
      (∫ t in Ioc 0 Y.s, |t - R.G.τ e| * Y.D t) := by
    apply setIntegral_mono_set hintI (hf := ?_) (hst := ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact mul_nonneg (abs_nonneg _) (Y.D_nn (Ioc_subset_Icc_self hx))
    · exact Eventually.of_forall (fun x hx => hJ hx)
  have hIoc_eq : (∫ t in Ioc 0 Y.s, |t - R.G.τ e| * Y.D t) =
      ∫ t in (0:ℝ)..Y.s, |t - R.G.τ e| * Y.D t :=
    (intervalIntegral.integral_of_le Y.origin).symm
  have h1 : (∫ t in J, |t - R.G.τ e| * Y.D t) ≤ 3456002 * R.G.θ e := by
    have hmin : min (R.G.θ e) (1 + max 0 (Real.log (R.G.θ e))) ≤ R.G.θ e := min_le_left _ _
    have harc := arc_moment R s hp
    have hbound : (∫ t in (0:ℝ)..Y.s, |t - R.G.τ e| * Y.D t) ≤
        3456002 * R.G.θ e :=
      (harc.trans (mul_le_mul_of_nonneg_left hmin (by norm_num))).trans_eq (by ring)
    exact (hmono1.trans hIoc_eq.le).trans hbound
  have hstep : (∫ t in J, |t - π| * Y.D t) ≤
      3456002 * R.G.θ e + R.K * R.N ^ d₂ * R.G.θ e := by
    have hmul := mul_le_mul_of_nonneg_left hDle (abs_nonneg (π - R.G.τ e))
    nlinarith [hsplit, h1, hmul, hshift]
  have hcoef : 0 ≤ 3456002 + R.K * R.N ^ d₂ := by
    have hK : 0 ≤ R.K := by
      unfold Trial.K Local.Edges.common
      have : 0 ≤ R.C := by linarith [R.high]
      positivity
    positivity
  calc (∫ t in J, |t - π| * Y.D t)
      ≤ (3456002 + R.K * R.N ^ d₂) * R.G.θ e := by linarith [hstep]
    _ ≤ (3456002 + R.K * R.N ^ d₂) * R.N ^ (-χ) :=
        mul_le_mul_of_nonneg_left hχ hcoef

/-- `D_e` mass outside the recent window, bounded by `A₀L` times the
`ω_e`-mass there. -/
lemma dStar_recentBad_le (hrec : R.G.recent R.L e) :
    (R.G.path e).dStar.μ.real (recentBad R e) ≤ (R.G.path e).Z * R.G.R e := by
  let P := R.G.path e
  let E := R.G.extra e
  have hq : ∀ t ∈ (recentBad R e) ∩ Icc (-P.d) P.s, P.qHat t ≤ 1 := by
    intro t ht
    rw [Pulse.qHat]
    have h0 : 0 ≤ max t 0 := le_max_right _ _
    have h1 : max t 0 ≤ P.s := (max_le_iff).mpr ⟨ht.2.2, P.origin⟩
    exact P.scale_upper _ ⟨h0, h1⟩
  have h := E.dStar_bound (A := recentBad R e) (recentBad_meas R e)
    (by norm_num : (0:ℝ) ≤ 1) hq
  have hmass : E.ω.μ.real (recentBad R e) = R.G.R e := by
    simpa [recentBad, Local.Edges.μ] using (recentCentre_spec R e).2.symm
  simpa [P, E, hmass] using h

/-- The recent-type small moment of `l:pinmoments`(a) in one history.  The
admissible time is in the recent window, and the mass outside it is paid by
the `R_e ≤ N^{-1/1000}` tail. -/
lemma single_copy_moment_recent_projected (hrec : R.G.recent R.L e)
    {π : ℝ} {J : Set ℝ} (hJm : MeasurableSet J) (hJ : J ⊆ Ioc 0 R.P.s)
    (hπ0 : 0 ≤ π) (hπs : π ≤ R.P.s) (hπnot : ∃ u, u ∉ recentBad R e ∧ π = max u 0) :
    (∫ t in J, |t - π| * (R.G.path e).D t) ≤
      (R.G.path e).Z * (2 * R.G.Δ * R.N ^ (4 * R.L.sigma) +
        R.P.s * R.N ^ (-(1 / 1000 : ℝ))) := by
  let Y := R.G.path e
  let c := recentCentre R e
  have hΔ : 0 ≤ R.G.Δ := Real.rpow_nonneg R.nn.le _
  have hJY : J ⊆ Y.J := fun t ht => Ioc_subset_Icc_self (hJ ht)
  have hcontY : ContinuousOn (fun t : ℝ => |t - π| * Y.D t) Y.J :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn.mono (subset_univ _)).mul Y.cD
  have hint : IntegrableOn (fun t => |t - π| * Y.D t) J := Y.interval hJY hcontY
  have hintD : IntegrableOn Y.D J := Y.interval hJY Y.cD
  have hmeasB : MeasurableSet (recentBad R e) := recentBad_meas R e
  have hA1m : MeasurableSet (J ∩ recentBad R e) := hJm.inter hmeasB
  have hA2m : MeasurableSet (J \ recentBad R e) := hJm.diff hmeasB
  have hintA1 : IntegrableOn (fun t => |t - π| * Y.D t) (J ∩ recentBad R e) :=
    hint.mono_set inter_subset_left
  have hintA2 : IntegrableOn (fun t => |t - π| * Y.D t) (J \ recentBad R e) :=
    hint.mono_set sdiff_subset
  have hdisj : Disjoint (J ∩ recentBad R e) (J \ recentBad R e) := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact hx2.2 hx1.2
  have hunion : (J ∩ recentBad R e) ∪ (J \ recentBad R e) = J := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact hx.1
      · exact hx.1
    · intro hx
      by_cases hB : x ∈ recentBad R e
      · exact Or.inl ⟨hx, hB⟩
      · exact Or.inr ⟨hx, hB⟩
  have hpart := setIntegral_union hdisj hA2m hintA1 hintA2
  have hout : (∫ t in J ∩ recentBad R e, |t - π| * Y.D t) ≤
      R.P.s * ((R.G.path e).Z * R.G.R e) := by
    have hbound : ∀ t ∈ J ∩ recentBad R e, |t - π| * Y.D t ≤
        R.P.s * Y.D t := by
      intro t ht
      have ht0 : 0 ≤ t := (hJ ht.1).1.le
      have hts : t ≤ R.P.s := (hJ ht.1).2
      have habs : |t - π| ≤ R.P.s := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right habs (Y.D_nn (hJY ht.1))
    have hintD1 : IntegrableOn Y.D (J ∩ recentBad R e) := hintD.mono_set inter_subset_left
    have hle := setIntegral_mono_on (hint.mono_set inter_subset_left)
      (hintD1.const_mul _) hA1m hbound
    rw [integral_const_mul] at hle
    have hD := setIntegral_D_le_dStar (R:=R) (e:=e)
      (A' := J ∩ recentBad R e) (B := recentBad R e)
      (fun t ht => hJ ht.1) inter_subset_right hmeasB
    have htail := dStar_recentBad_le (R:=R) (e:=e) hrec
    exact hle.trans (mul_le_mul_of_nonneg_left (hD.trans htail) R.P.origin)
  have hin : (∫ t in J \ recentBad R e, |t - π| * Y.D t) ≤
      2 * R.G.Δ * ((R.G.path e).Z * R.N ^ (4 * R.L.sigma)) := by
    have hbound : ∀ t ∈ J \ recentBad R e, |t - π| * Y.D t ≤
        2 * R.G.Δ * Y.D t := by
      intro t ht
      have htnot : t ∉ recentBad R e := ht.2
      have htc : |t - c| ≤ R.G.Δ := by
        change ¬ (R.G.Δ < |t - recentCentre R e|) at htnot
        exact le_of_not_gt htnot
      obtain ⟨u, hu, rfl⟩ := hπnot
      have huc : |u - c| ≤ R.G.Δ := le_of_not_gt hu
      have h2 : |t - max u 0| ≤ 2 * R.G.Δ := by
        have ht0 := (hJ ht.1).1
        rw [abs_le]
        obtain ⟨a,b⟩ := abs_le.mp htc
        obtain ⟨d,f⟩ := abs_le.mp huc
        rcases le_total u 0 with h|h
        · rw [max_eq_right h]; constructor <;> linarith
        · rw [max_eq_left h]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right h2 (Y.D_nn (hJY ht.1))
    have hintD2 : IntegrableOn Y.D (J \ recentBad R e) := hintD.mono_set sdiff_subset
    have hle := setIntegral_mono_on (hint.mono_set sdiff_subset)
      (hintD2.const_mul _) hA2m hbound
    rw [integral_const_mul] at hle
    have hD : (∫ t in J \ recentBad R e, Y.D t) ≤ R.G.star e :=
      integral_D_le_star (R:=R) (e:=e) (fun t ht => hJY ht.1)
    have hstar : R.G.star e ≤ (R.G.path e).Z * R.N ^ (4 * R.L.sigma) := by
      calc R.G.star e ≤ (R.G.path e).Z * R.G.w e := star_le_Z_weight (R:=R) (e:=e)
        _ ≤ (R.G.path e).Z * R.N ^ (4 * R.L.sigma) := by
          exact mul_le_mul_of_nonneg_left hrec.1 (R.G.path e).ZZ.le
    exact hle.trans (mul_le_mul_of_nonneg_left (hD.trans hstar) (by positivity))
  have hsplit : (∫ t in J, |t - π| * Y.D t) =
      (∫ t in J ∩ recentBad R e, |t - π| * Y.D t) +
        (∫ t in J \ recentBad R e, |t - π| * Y.D t) := by
    rw [← hpart, hunion]
  have hZ : 0 ≤ (R.G.path e).Z := (R.G.path e).ZZ.le
  have hs0 : 0 ≤ R.P.s := R.P.origin
  calc (∫ t in J, |t - π| * Y.D t)
      = (∫ t in J ∩ recentBad R e, |t - π| * Y.D t) +
          (∫ t in J \ recentBad R e, |t - π| * Y.D t) := hsplit
    _ ≤ R.P.s * ((R.G.path e).Z * R.G.R e) +
          2 * R.G.Δ * ((R.G.path e).Z * R.N ^ (4 * R.L.sigma)) :=
        add_le_add hout hin
    _ = (R.G.path e).Z * (2 * R.G.Δ * R.N ^ (4 * R.L.sigma) +
          R.P.s * R.G.R e) := by ring
    _ ≤ (R.G.path e).Z * (2 * R.G.Δ * R.N ^ (4 * R.L.sigma) +
          R.P.s * R.N ^ (-(1 / 1000 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hZ
        have hRe : R.G.R e ≤ R.N ^ (-(1 / 1000 : ℝ)) := hrec.2
        nlinarith [hRe, hs0]

lemma single_copy_moment_recent (hrec : R.G.recent R.L e)
    {π : ℝ} {J : Set ℝ} (hJm : MeasurableSet J) (hJ : J ⊆ Ioc 0 R.P.s)
    (hπ0 : 0 ≤ π) (hπs : π ≤ R.P.s) (hπnot : π ∉ recentBad R e) :
    (∫ t in J, |t - π| * (R.G.path e).D t) ≤
      (R.G.path e).Z * (2 * R.G.Δ * R.N ^ (4 * R.L.sigma) +
        R.P.s * R.N ^ (-(1 / 1000 : ℝ))) :=
  R.single_copy_moment_recent_projected hrec hJm hJ hπ0 hπs
    ⟨π, hπnot, (max_eq_left hπ0).symm⟩

/-- A common upper bound for the three off-matching cases in one history:
isolated (large or small weight), weak-type, and recent. -/
noncomputable def offAngleMomentBound (R : Trial A) (e : Edge A.n) (d₂ : ℝ) : ℝ :=
  max ((3456002 + R.K * R.N ^ d₂) * R.N ^ (-R.L.chi))
    (max (R.P.s * (1728003 * R.K * R.N ^ (-(1 : ℝ) / 10)))
      (max (R.P.s * R.N ^ (-R.L.a / 2))
        ((R.G.path e).Z * (2 * R.G.Δ * R.N ^ (4 * R.L.sigma) +
          R.P.s * R.N ^ (-(1 / 1000 : ℝ))))))

/-- Abstract max lemma used to assemble the four off-matching terms. -/
lemma offAngle_moment_max_le {B1 B2 B3 B4 T : ℝ}
    (h1 : B1 ≤ T) (h2 : B2 ≤ T) (h3 : B3 ≤ T) (h4 : B4 ≤ T) :
    max B1 (max B2 (max B3 B4)) ≤ T := by
  rw [max_le_iff]
  refine ⟨h1, ?_⟩
  rw [max_le_iff]
  refine ⟨h2, ?_⟩
  rw [max_le_iff]
  exact ⟨h3, h4⟩

/-- Abstract first term of `offAngleMomentBound`. -/
lemma offAngle_term1_le {N K χ d₂ : ℝ} (hN : 1 ≤ N)
    (hC1 : 16 * 3456002 ≤ N ^ (χ / 2))
    (hK1 : 16 * 288 * N ^ (χ / 160) ≤ N ^ (χ / 2))
    (hKN : K * N ^ d₂ ≤ 288 * N ^ (χ / 160)) :
    (3456002 + K * N ^ d₂) * N ^ (-χ) ≤ N ^ (-χ / 2) / 8 := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hfac : 3456002 + K * N ^ d₂ ≤ N ^ (χ / 2) / 8 := by
    have h1 : (3456002:ℝ) ≤ N ^ (χ / 2) / 16 := by linarith
    have h2 : K * N ^ d₂ ≤ N ^ (χ / 2) / 16 := by linarith [hKN, hK1]
    linarith
  have hhalf : N ^ (χ / 2) * N ^ (-χ) = N ^ (-χ / 2) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hpos : 0 ≤ N ^ (-χ / 2) := Real.rpow_nonneg hNpos.le _
  calc (3456002 + K * N ^ d₂) * N ^ (-χ)
      ≤ (N ^ (χ / 2) / 8) * N ^ (-χ) :=
        mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hNpos.le _)
    _ = (N ^ (χ / 2) * N ^ (-χ)) / 8 := by ring
    _ = N ^ (-χ / 2) / 8 := by rw [hhalf]

/-- Abstract small-weight term of `offAngleMomentBound`. -/
lemma offAngle_term2_le {N K s χ : ℝ} (hN : 1 ≤ N)
    (hs1 : s ≤ 1) (hK0 : 0 ≤ K)
    (hK : K ≤ 288 * N ^ (χ / 800))
    (hB2 : 8 * 1728003 * 288 * N ^ (-(1:ℝ)/10 + χ / 800) ≤ N ^ (-χ / 2)) :
    s * (1728003 * K * N ^ (-(1:ℝ)/10)) ≤ N ^ (-χ / 2) / 8 := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hKneg : K * N ^ (-(1:ℝ)/10) ≤
      288 * N ^ (-(1:ℝ)/10 + χ / 800) := by
    calc K * N ^ (-(1:ℝ)/10)
        ≤ (288 * N ^ (χ / 800)) * N ^ (-(1:ℝ)/10) :=
          mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hNpos.le _)
      _ = 288 * (N ^ (χ / 800) * N ^ (-(1:ℝ)/10)) := by ring
      _ = 288 * N ^ (χ / 800 + -(1:ℝ)/10) := by rw [← Real.rpow_add hNpos]
      _ = 288 * N ^ (-(1:ℝ)/10 + χ / 800) := by congr 1; ring
  have hA0 : 0 ≤ 1728003 * K * N ^ (-(1:ℝ)/10) := by
    exact mul_nonneg (mul_nonneg (by norm_num) hK0) (Real.rpow_nonneg hNpos.le _)
  have h1 : s * (1728003 * K * N ^ (-(1:ℝ)/10)) ≤
      1728003 * K * N ^ (-(1:ℝ)/10) := by
    have hle := mul_le_mul_of_nonneg_right hs1 hA0
    calc s * (1728003 * K * N ^ (-(1:ℝ)/10))
        ≤ 1 * (1728003 * K * N ^ (-(1:ℝ)/10)) := hle
      _ = 1728003 * K * N ^ (-(1:ℝ)/10) := by rw [one_mul]
  have h2 : 1728003 * K * N ^ (-(1:ℝ)/10) ≤
      1728003 * (288 * N ^ (-(1:ℝ)/10 + χ / 800)) := by
    calc 1728003 * K * N ^ (-(1:ℝ)/10)
        = 1728003 * (K * N ^ (-(1:ℝ)/10)) := by ring
      _ ≤ 1728003 * (288 * N ^ (-(1:ℝ)/10 + χ / 800)) :=
          mul_le_mul_of_nonneg_left hKneg (by norm_num)
  have h3 : 8 * (1728003 * (288 * N ^ (-(1:ℝ)/10 + χ / 800))) ≤ N ^ (-χ / 2) := by
    simpa [mul_assoc] using hB2
  have hpos : 0 ≤ N ^ (-χ / 2) := Real.rpow_nonneg hNpos.le _
  have htarget : 1728003 * (288 * N ^ (-(1:ℝ)/10 + χ / 800)) ≤ N ^ (-χ / 2) / 8 := by
    linarith [h3, hpos]
  exact h1.trans (h2.trans htarget)

/-- Abstract weak-type term of `offAngleMomentBound`. -/
lemma offAngle_term3_le {N s a χ : ℝ} (hN : 1 ≤ N) (hs1 : s ≤ 1)
    (hB3 : 8 * N ^ (-a / 2) ≤ N ^ (-χ / 2)) :
    s * N ^ (-a / 2) ≤ N ^ (-χ / 2) / 8 := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hA0 : 0 ≤ N ^ (-a / 2) := Real.rpow_nonneg hNpos.le _
  have h1 : s * N ^ (-a / 2) ≤ N ^ (-a / 2) := by
    have hle := mul_le_mul_of_nonneg_right hs1 hA0
    calc s * N ^ (-a / 2) ≤ 1 * N ^ (-a / 2) := hle
      _ = N ^ (-a / 2) := by rw [one_mul]
  have htarget : N ^ (-a / 2) ≤ N ^ (-χ / 2) / 8 := by linarith
  exact h1.trans htarget

/-- Abstract recent term of `offAngleMomentBound`. -/
lemma offAngle_term4_le {N s Z Δ σ χ : ℝ} (hN : 1 ≤ N)
    (hs1 : s ≤ 1) (hs0 : 0 ≤ s)
    (hZ : Z ≤ Real.log N) (hlog : 0 ≤ Real.log N)
    (hΔ : Δ = N ^ (-(3:ℝ)/100))
    (h4a : 2 * Real.log N * N ^ (-(3:ℝ)/100 + 4 * σ) ≤ N ^ (-χ / 2) / 16)
    (h4b : Real.log N * N ^ (-(1 / 1000 : ℝ)) ≤ N ^ (-χ / 2) / 16) :
    Z * (2 * Δ * N ^ (4 * σ) + s * N ^ (-(1 / 1000 : ℝ))) ≤ N ^ (-χ / 2) / 8 := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  rw [hΔ]
  have hinner_nn : 0 ≤ 2 * N ^ (-(3:ℝ)/100) * N ^ (4 * σ) +
      s * N ^ (-(1 / 1000 : ℝ)) := by
    have hfirst : 0 ≤ 2 * N ^ (-(3:ℝ)/100) * N ^ (4 * σ) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hNpos.le _))
        (Real.rpow_nonneg hNpos.le _)
    have hsecond : 0 ≤ s * N ^ (-(1 / 1000 : ℝ)) :=
      mul_nonneg hs0 (Real.rpow_nonneg hNpos.le _)
    exact add_nonneg hfirst hsecond
  have hZle : Z * (2 * N ^ (-(3:ℝ)/100) * N ^ (4 * σ) +
      s * N ^ (-(1 / 1000 : ℝ))) ≤
      Real.log N * (2 * N ^ (-(3:ℝ)/100) * N ^ (4 * σ) +
        s * N ^ (-(1 / 1000 : ℝ))) :=
    mul_le_mul_of_nonneg_right hZ hinner_nn
  have h1 : 2 * N ^ (-(3:ℝ)/100) * N ^ (4 * σ) =
      2 * N ^ (-(3:ℝ)/100 + 4 * σ) := by
    calc 2 * N ^ (-(3:ℝ)/100) * N ^ (4 * σ)
        = 2 * (N ^ (-(3:ℝ)/100) * N ^ (4 * σ)) := by ring
      _ = 2 * N ^ (-(3:ℝ)/100 + 4 * σ) := by rw [← Real.rpow_add hNpos]
  have h2 : s * N ^ (-(1 / 1000 : ℝ)) ≤ N ^ (-(1 / 1000 : ℝ)) := by
    have hle := mul_le_mul_of_nonneg_right hs1
      (Real.rpow_nonneg hNpos.le (-(1 / 1000 : ℝ)))
    calc s * N ^ (-(1 / 1000 : ℝ)) ≤ 1 * N ^ (-(1 / 1000 : ℝ)) := hle
      _ = N ^ (-(1 / 1000 : ℝ)) := by rw [one_mul]
  have hinner_le : 2 * N ^ (-(3:ℝ)/100) * N ^ (4 * σ) +
      s * N ^ (-(1 / 1000 : ℝ)) ≤
      2 * N ^ (-(3:ℝ)/100 + 4 * σ) + N ^ (-(1 / 1000 : ℝ)) := by
    rw [h1]
    exact add_le_add (le_refl _) h2
  have hlog_inner : Real.log N * (2 * N ^ (-(3:ℝ)/100) * N ^ (4 * σ) +
      s * N ^ (-(1 / 1000 : ℝ))) ≤
      Real.log N * (2 * N ^ (-(3:ℝ)/100 + 4 * σ) + N ^ (-(1 / 1000 : ℝ))) :=
    mul_le_mul_of_nonneg_left hinner_le hlog
  have hpos : 0 ≤ N ^ (-χ / 2) := Real.rpow_nonneg hNpos.le _
  calc Z * (2 * N ^ (-(3:ℝ)/100) * N ^ (4 * σ) + s * N ^ (-(1 / 1000 : ℝ)))
      ≤ Real.log N * (2 * N ^ (-(3:ℝ)/100) * N ^ (4 * σ) + s * N ^ (-(1 / 1000 : ℝ))) := hZle
    _ ≤ Real.log N * (2 * N ^ (-(3:ℝ)/100 + 4 * σ) + N ^ (-(1 / 1000 : ℝ))) := hlog_inner
    _ = 2 * Real.log N * N ^ (-(3:ℝ)/100 + 4 * σ) +
          Real.log N * N ^ (-(1 / 1000 : ℝ)) := by ring
    _ ≤ N ^ (-χ / 2) / 16 + N ^ (-χ / 2) / 16 := by
        exact add_le_add h4a h4b
    _ ≤ N ^ (-χ / 2) / 8 := by linarith

/-- Off-matching one-history estimate in the nonpaired forest.  The
classification `p:local` gives isolated, weak-type, or recent; if the
edge is not in the matching (`¬ angle`) then the isolated case has
`θ_e ≤ N^{-χ}`.  For large isolated weight the centre condition comes
from the admissible times; small isolated weight uses `D_e^* ≤ A₀Lw_e`.
-/
lemma single_copy_moment_pin (s : R.Stopped) (hnotTiny : ¬ R.P.tiny e)
    (hnotAngle : ¬ R.G.angle R.L e)
    (hclass : R.G.isolated R.L e ∨ R.G.star e ≤ R.N ^ (-R.L.a / 2) ∨
      R.G.recent R.L e)
    {π : ℝ} {J : Set ℝ} (hJm : MeasurableSet J) (hJ : J ⊆ Ioc 0 R.P.s)
    (hπ0 : 0 ≤ π) (hπs : π ≤ R.P.s) {d₂ : ℝ}
    (hπLarge : R.G.isolated R.L e → R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
      |π - R.G.τ e| ≤ R.N ^ d₂ * R.G.h e)
    (hπRecent : R.G.recent R.L e → R.N ^ (-R.L.a / 2) < R.G.star e →
      ∃ u, u ∉ recentBad R e ∧ π = max u 0) :
    (∫ t in J, |t - π| * (R.G.path e).D t) ≤
      offAngleMomentBound R e d₂ := by
  have hK : 0 ≤ R.K := by
    unfold Trial.K Local.Edges.common
    have : 0 ≤ R.C := by linarith [R.high]
    positivity
  let B1 : ℝ := (3456002 + R.K * R.N ^ d₂) * R.N ^ (-R.L.chi)
  let B2 : ℝ := R.P.s * (1728003 * R.K * R.N ^ (-(1 : ℝ) / 10))
  let B3 : ℝ := R.P.s * R.N ^ (-R.L.a / 2)
  let B4 : ℝ := (R.G.path e).Z * (2 * R.G.Δ * R.N ^ (4 * R.L.sigma) +
    R.P.s * R.N ^ (-(1 / 1000 : ℝ)))
  change (∫ t in J, |t - π| * (R.G.path e).D t) ≤
    max B1 (max B2 (max B3 B4))
  rcases hclass with hiso | hweak | hrec
  · have hθle : R.G.θ e ≤ R.N ^ (-R.L.chi) := by
      have hnot : ¬ (R.N ^ (-R.L.chi) ≤ R.G.θ e) := fun h => hnotAngle ⟨hiso, h⟩
      exact le_of_lt (lt_of_not_ge hnot)
    have hpass : R.passing e := ⟨hiso, hnotTiny⟩
    by_cases hw : R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e
    · have h := single_copy_moment_isolated (R:=R) (e:=e) s hpass hJm hJ
        (hπLarge hiso hw) hθle
      exact h.trans (le_max_left B1 (max B2 (max B3 B4)))
    · have hlt : R.G.w e < R.N ^ (-(1 : ℝ) / 10) := lt_of_not_ge hw
      have hstar : R.G.star e ≤ 1728003 * R.K * R.N ^ (-(1 : ℝ) / 10) := by
        calc R.G.star e ≤ 1728003 * R.K * R.G.w e := star_le_weight R s hpass
          _ ≤ 1728003 * R.K * R.N ^ (-(1 : ℝ) / 10) := by
            exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
      have h := single_copy_moment_of_star_le (R:=R) (e:=e) hJm hJ hπ0 hπs hstar
      exact h.trans ((le_max_left B2 (max B3 B4)).trans
        (le_max_right B1 (max B2 (max B3 B4))))
  · have h := single_copy_moment_of_star_le (R:=R) (e:=e) hJm hJ hπ0 hπs hweak
    exact h.trans ((le_max_left B3 B4).trans
      ((le_max_right B2 (max B3 B4)).trans (le_max_right B1 (max B2 (max B3 B4)))))
  · by_cases hweak : R.G.star e ≤ R.N ^ (-R.L.a / 2)
    · exact (R.single_copy_moment_of_star_le hJm hJ hπ0 hπs hweak).trans
        ((le_max_left B3 B4).trans
          ((le_max_right B2 (max B3 B4)).trans (le_max_right B1 (max B2 (max B3 B4)))))
    have h := R.single_copy_moment_recent_projected hrec hJm hJ hπ0 hπs
      (hπRecent hrec (lt_of_not_ge hweak))
    exact h.trans ((le_max_right B3 B4).trans
      ((le_max_right B2 (max B3 B4)).trans (le_max_right B1 (max B2 (max B3 B4)))))

lemma single_copy_moment_off_angle (s : R.Stopped) (hnotTiny : ¬ R.P.tiny e)
    (hnotAngle : ¬ R.G.angle R.L e)
    (hclass : R.G.isolated R.L e ∨ R.G.star e ≤ R.N ^ (-R.L.a / 2) ∨
      R.G.recent R.L e)
    {π : ℝ} {J : Set ℝ} (hJm : MeasurableSet J) (hJ : J ⊆ Ioc 0 R.P.s)
    (hπ0 : 0 ≤ π) (hπs : π ≤ R.P.s) {d₂ : ℝ}
    (hπLarge : R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
      |π - R.G.τ e| ≤ R.N ^ d₂ * R.G.h e)
    (hπRecent : R.G.recent R.L e → π ∉ recentBad R e) :
    (∫ t in J, |t - π| * (R.G.path e).D t) ≤
      offAngleMomentBound R e d₂ :=
  R.single_copy_moment_pin s hnotTiny hnotAngle hclass hJm hJ hπ0 hπs
    (fun _ => hπLarge) (fun hr _ => ⟨π, hπRecent hr, (max_eq_left hπ0).symm⟩)

/-- Two-history off-matching estimate, before absorbing the constants:
this is `l:pinmoments`(a) for a nonpaired forest edge outside the
matching, assembled from the isolated, weak-type and recent cases. -/
lemma two_copy_moment_off_angle (S : Trial A) (sR : R.Stopped) (sS : S.Stopped)
    (hnotTinyR : ¬ R.P.tiny e) (hnotTinyS : ¬ S.P.tiny e)
    (hnotAngleR : ¬ R.G.angle R.L e) (hnotAngleS : ¬ S.G.angle S.L e)
    (hclassR : R.G.isolated R.L e ∨ R.G.star e ≤ R.N ^ (-R.L.a / 2) ∨
      R.G.recent R.L e)
    (hclassS : S.G.isolated S.L e ∨ S.G.star e ≤ S.N ^ (-S.L.a / 2) ∨
      S.G.recent S.L e)
    {π : ℝ} {J : Set ℝ} (hJm : MeasurableSet J) (hJcompact : IsCompact J)
    (hJR : J ⊆ Ioc 0 R.P.s) (hJS : J ⊆ Ioc 0 S.P.s)
    (hπ0 : 0 ≤ π) (hπR : π ≤ R.P.s) (hπS : π ≤ S.P.s) {d₂ : ℝ}
    (hπLargeR : R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
      |π - R.G.τ e| ≤ R.N ^ d₂ * R.G.h e)
    (hπLargeS : S.N ^ (-(1 : ℝ) / 10) ≤ S.G.w e →
      |π - S.G.τ e| ≤ S.N ^ d₂ * S.G.h e)
    (hπRecentR : R.G.recent R.L e → π ∉ recentBad R e)
    (hπRecentS : S.G.recent S.L e → π ∉ recentBad S e) :
    (∫ t in J, |t - π| * R.kernel S e e t) ≤
      4 * (offAngleMomentBound R e d₂ + offAngleMomentBound S e d₂) := by
  have hJR' : J ⊆ R.P.J := hJR.trans Ioc_subset_Icc_self
  have hJS' : J ⊆ S.P.J := hJS.trans Ioc_subset_Icc_self
  have hk := kernel_moment_le (R:=R) (e:=e) S π hJm hJcompact hJR' hJS'
  have hR := single_copy_moment_off_angle (R:=R) (e:=e) sR hnotTinyR hnotAngleR
    hclassR hJm hJR hπ0 hπR hπLargeR hπRecentR
  have hS := single_copy_moment_off_angle (R:=S) (e:=e) sS hnotTinyS hnotAngleS
    hclassS hJm hJS hπ0 hπS hπLargeS hπRecentS
  linarith

/-- Two-history small-mass form of `l:pinmoments`(a): this is the
small-weight and weak-type alternative, after the arithmetic--geometric
mean reduction. -/
lemma two_copy_moment_of_star_le (S : Trial A)
    {π : ℝ} {J : Set ℝ} (hJm : MeasurableSet J) (hJcompact : IsCompact J)
    (hJR : J ⊆ Ioc 0 R.P.s) (hJS : J ⊆ Ioc 0 S.P.s)
    (hπ0 : 0 ≤ π) (hπR : π ≤ R.P.s) (hπS : π ≤ S.P.s)
    {εR εS : ℝ}
    (hR : R.G.star e ≤ εR) (hS : S.G.star e ≤ εS) :
    (∫ t in J, |t - π| * R.kernel S e e t) ≤
      4 * (R.P.s * εR + S.P.s * εS) := by
  have hJR' : J ⊆ R.P.J := hJR.trans Ioc_subset_Icc_self
  have hJS' : J ⊆ S.P.J := hJS.trans Ioc_subset_Icc_self
  have hk := kernel_moment_le (R:=R) (e:=e) S π hJm hJcompact hJR' hJS'
  have hR' := single_copy_moment_of_star_le (R:=R) (e:=e) hJm hJR hπ0 hπR hR
  have hS' := single_copy_moment_of_star_le (R:=S) (e:=e) hJm hJS hπ0 hπS hS
  linarith

/-- Two-history recent-type form of `l:pinmoments`(a), after the
arithmetic--geometric mean reduction. -/
lemma two_copy_moment_recent (S : Trial A)
    (hrecR : R.G.recent R.L e) (hrecS : S.G.recent S.L e)
    {π : ℝ} {J : Set ℝ} (hJm : MeasurableSet J) (hJcompact : IsCompact J)
    (hJR : J ⊆ Ioc 0 R.P.s) (hJS : J ⊆ Ioc 0 S.P.s)
    (hπ0 : 0 ≤ π) (hπR : π ≤ R.P.s) (hπS : π ≤ S.P.s)
    (hπnotR : π ∉ recentBad R e) (hπnotS : π ∉ recentBad S e) :
    (∫ t in J, |t - π| * R.kernel S e e t) ≤
      4 * (((R.G.path e).Z * (2 * R.G.Δ * R.N ^ (4 * R.L.sigma) +
          R.P.s * R.N ^ (-(1 / 1000 : ℝ)))) +
        ((S.G.path e).Z * (2 * S.G.Δ * S.N ^ (4 * S.L.sigma) +
          S.P.s * S.N ^ (-(1 / 1000 : ℝ))))) := by
  have hJR' : J ⊆ R.P.J := hJR.trans Ioc_subset_Icc_self
  have hJS' : J ⊆ S.P.J := hJS.trans Ioc_subset_Icc_self
  have hk := kernel_moment_le (R:=R) (e:=e) S π hJm hJcompact hJR' hJS'
  have hR := single_copy_moment_recent (R:=R) (e:=e) hrecR hJm hJR hπ0 hπR hπnotR
  have hS := single_copy_moment_recent (R:=S) (e:=e) hrecS hJm hJS hπ0 hπS hπnotS
  linarith

/-- Two-history form of the isolated off-matching bound of `l:pinmoments`. -/
lemma two_copy_moment_isolated (S : Trial A) (sR : R.Stopped) (sS : S.Stopped)
    (hpR : R.passing e) (hpS : S.passing e)
    {π : ℝ} {J : Set ℝ} (hJm : MeasurableSet J) (hJcompact : IsCompact J)
    (hJR : J ⊆ Ioc 0 R.P.s) (hJS : J ⊆ Ioc 0 S.P.s)
    {d₂ χ : ℝ}
    (hπR : |π - R.G.τ e| ≤ R.N ^ d₂ * R.G.h e)
    (hπS : |π - S.G.τ e| ≤ S.N ^ d₂ * S.G.h e)
    (hχR : R.G.θ e ≤ R.N ^ (-χ)) (hχS : S.G.θ e ≤ S.N ^ (-χ)) :
    (∫ t in J, |t - π| * R.kernel S e e t) ≤
      4 * ((3456002 + R.K * R.N ^ d₂) * R.N ^ (-χ) +
        (3456002 + S.K * S.N ^ d₂) * S.N ^ (-χ)) := by
  have hJR' : J ⊆ R.P.J := hJR.trans Ioc_subset_Icc_self
  have hJS' : J ⊆ S.P.J := hJS.trans Ioc_subset_Icc_self
  have hk := kernel_moment_le (R:=R) (e:=e) S π hJm hJcompact hJR' hJS'
  have hR := single_copy_moment_isolated (R:=R) (e:=e) sR hpR hJm hJR hπR hχR
  have hS := single_copy_moment_isolated (R:=S) (e:=e) sS hpS hJm hJS hπS hχS
  linarith

/-! ### On-matching adjacent terms (`eq:matchpin`) -/

/-- A non-fused edge satisfies `Q_e > N^{-1/3+ν}`.  This is the formal
version of the paper's `Q_e ≥ N^{-1/3+ν}` for nonpaired forest edges under
the fixed `ν` pairing. -/
lemma Q_lower_of_not_fuse (h : ¬ R.G.fuse R.L e) :
    R.N ^ (-(1/3:ℝ)+R.L.nu) < R.G.Q e := by
  unfold Local.Edges.fuse at h
  exact lt_of_not_ge h

/-- Under `¬ fuse` and `angle`, the `N^{d₂}h_e` centre bound implies the
`H_ν/8` bound used by `U_subset_window`, provided the elementary arithmetic
inequality on the two exponents holds. -/
lemma center_le_H8 (s : R.Stopped) (hnotFuse : ¬ R.G.fuse R.L e)
    (hangle : R.G.angle R.L e) {π : ℝ} {d₂ : ℝ}
    (hcenter : |π - R.G.τ e| ≤ R.N ^ d₂ * R.G.h e)
    (hN : R.N ^ d₂ * R.N ^ (-3*R.L.nu + R.L.chi) ≤ R.N ^ (-R.L.nu) / 8) :
    |π - R.G.τ e| ≤ R.G.H R.L / 8 := by
  have hQ : R.N ^ (-(1/3:ℝ)+R.L.nu) ≤ R.G.Q e :=
    (Q_lower_of_not_fuse (R:=R) (e:=e) hnotFuse).le
  have hh : R.G.h e ≤ R.N ^ (-3*R.L.nu + R.L.chi) :=
    (R.G.angular_window R.L (R.sizes s) s.tests hangle hQ).1
  calc |π - R.G.τ e| ≤ R.N ^ d₂ * R.G.h e := hcenter
    _ ≤ R.N ^ d₂ * R.N ^ (-3*R.L.nu + R.L.chi) :=
        mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg R.nn.le _)
    _ ≤ R.N ^ (-R.L.nu) / 8 := hN
    _ = R.G.H R.L / 8 := rfl

/-- Eventual form of `center_le_H8` for trials with `R.q = qChoice`.
The threshold is uniform in the family and the trial, since it only uses the
background exponents. -/
lemma eventually_center_H8 (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family} (R : Trial A), A.n = n →
      R.q = qChoice bg err herr →
      ∀ {e : Edge A.n} (_s : R.Stopped), ¬ R.G.fuse R.L e → R.G.angle R.L e →
      ∀ {π : ℝ}, |π - R.G.τ e| ≤ R.N ^ (d2 bg) * R.G.h e →
      |π - R.G.τ e| ≤ R.G.H R.L / 8 := by
  filter_upwards [eventually_center_factor bg] with n hn
  intro A R hnA hq e _s hnotFuse hangle π hcenter
  have hNu : R.L.nu = nu bg := by
    simp [Trial.L, hq, qChoice, settings, testParams]
  have hChi : R.L.chi = chiMin bg := by
    simp only [Trial.L, hq, qChoice, settings, testParams, chiMin]
    rfl
  have hRN : R.N = (n:ℝ) := by
    change (A.n:ℝ) = n
    exact_mod_cast hnA
  have hN : R.N ^ (d2 bg) * R.N ^ (-3*R.L.nu + R.L.chi) ≤ R.N ^ (-R.L.nu) / 8 := by
    rw [hNu, hChi, hRN]
    exact hn
  exact center_le_H8 (R:=R) (e:=e) _s hnotFuse hangle hcenter hN

/-- From the admissible-time exceptional set: outside `edgeException` an
isolated edge of weight at least `N^{-1/10}` has `|t_e-τ_e| ≤ N^{d₂}h_e`. -/
lemma center_bound_of_not_edgeException {d₂ t : ℝ}
    (hi : R.G.isolated R.L e) (hw : R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e)
    (ht : t ∉ edgeException R e d₂) :
    |t - R.G.τ e| ≤ R.N ^ d₂ * R.G.h e := by
  have hnot : t ∉ centreBad R e d₂ := edgeException_centre R e hi hw ht
  unfold centreBad at hnot
  exact le_of_not_gt hnot

/-- Replacing `t` by its positive part `max t 0` cannot increase the
distance to a nonnegative centre `τ`. -/
lemma pos_part_center_le {t τ C : ℝ} (hτ : 0 ≤ τ) (h : |t - τ| ≤ C) :
    |max t 0 - τ| ≤ C := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht]; exact h
  · have ht0 : t ≤ 0 := le_of_not_ge ht
    rw [max_eq_right ht0]
    have hτt : τ ≤ C + t := by
      have := (abs_le.mp h).1
      linarith
    have hτC : τ ≤ C := by linarith
    simpa [zero_sub, abs_neg, abs_of_nonneg hτ] using hτC

/-- The same centre bound for the measured positive-prefix time `π_e`. -/
lemma center_bound_pi_of_not_edgeException {d₂ t : ℝ}
    (hi : R.G.isolated R.L e) (hw : R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e)
    (ht : t ∉ edgeException R e d₂) :
    |max t 0 - R.G.τ e| ≤ R.N ^ d₂ * R.G.h e :=
  pos_part_center_le (R.G.nearest e).1
    (center_bound_of_not_edgeException (R:=R) (e:=e) hi hw ht)

/-- Eventual form for the measured time `π_e=(t_e)_+`: an admissible
isolated edge of weight at least `N^{-1/10}` has its positive-prefix centre
inside the `H_ν/8` window. -/
lemma eventually_center_pi_H8 (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family} (R : Trial A), A.n = n →
      R.q = qChoice bg err herr →
      ∀ {e : Edge A.n} (s : R.Stopped), ¬ R.G.fuse R.L e → R.G.angle R.L e →
        R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
        ∀ {t : ℝ}, t ∉ edgeException R e (d2 bg) →
          |max t 0 - R.G.τ e| ≤ R.G.H R.L / 8 := by
  filter_upwards [eventually_center_H8 (bg:=bg) (err:=err) herr] with n hn
  intro A R hnA hq e s hnotFuse hangle hw t ht
  have hc : |max t 0 - R.G.τ e| ≤ R.N ^ (d2 bg) * R.G.h e :=
    center_bound_pi_of_not_edgeException (R:=R) (e:=e) hangle.1 hw ht
  exact hn (R := R) hnA hq (e := e) s hnotFuse hangle hc

/-- If the centre is within `H/8` of `τ_e`, then the positive-prefix
`H/8`-window about the centre is contained in the angular window of
`angular_window`. -/
lemma U_subset_window {π : ℝ}
    (hcenter : |π - R.G.τ e| ≤ R.G.H R.L / 8)
    {U : Set ℝ} (hU : ∀ t ∈ U, t ∈ Ioc 0 R.P.s ∧ |t - π| ≤ R.G.H R.L / 8) :
    U ⊆ R.G.window R.L e := by
  intro t ht
  obtain ⟨htI, htπ⟩ := hU t ht
  have hH : 0 < R.G.H R.L := R.G.H_pos R.L
  have ht0 : 0 ≤ t := htI.1.le
  have hts : t ≤ R.P.s := htI.2
  have hT : t ≤ (R.G.path e).T := by
    have hpathT : (R.G.path e).T = A.T := rfl
    rw [hpathT]
    exact hts.trans R.P.duration
  have hτt : |t - R.G.τ e| ≤ R.G.H R.L / 4 := by
    have htri : |t - R.G.τ e| ≤ |t - π| + |π - R.G.τ e| := abs_sub_le _ _ _
    linarith
  have hback : -(R.G.path e).a ≤ t := by
    have hpos : 0 < (R.G.path e).a := (R.G.path e).back
    linarith
  constructor
  · change max (-(R.G.path e).a) (R.G.τ e - R.G.H R.L / 4) ≤ t
    rw [max_le_iff]
    constructor
    · exact hback
    · have := (abs_le.mp hτt).1
      linarith
  · change t ≤ min (R.G.path e).T (R.G.τ e + R.G.H R.L / 4)
    rw [le_min_iff]
    constructor
    · exact hT
    · have := (abs_le.mp hτt).2
      linarith

/-- Monotonicity of the one-edge density integral. -/
lemma D_mono {e : Edge A.n} {J K : Set ℝ} (hJK : J ⊆ K) (hKmeas : MeasurableSet K) :
    R.G.D e J ≤ R.G.D e K := by
  unfold Local.Edges.D
  have hmeasJ : MeasurableSet (R.G.path e).J := by
    change MeasurableSet (Icc (0:ℝ) (R.G.path e).s)
    exact measurableSet_Icc
  have hmeas : MeasurableSet (K ∩ (R.G.path e).J) := hKmeas.inter hmeasJ
  have hint : IntegrableOn (R.G.path e).D (K ∩ (R.G.path e).J) :=
    (R.G.path e).interval (inter_subset_right) (R.G.path e).cD
  apply setIntegral_mono_set hint (hf := ?_) (hst := ?_)
  · filter_upwards [ae_restrict_mem hmeas] with x hx
    exact (R.G.path e).D_nn hx.2
  · exact Eventually.of_forall (fun x hx => ⟨hJK hx.1, hx.2⟩)

/-- Monotonicity of the summed density over the neighbours of an edge. -/
lemma totalD_mono {e : Edge A.n} {J K : Set ℝ} (hJK : J ⊆ K) (hKmeas : MeasurableSet K) :
    R.G.totalD e J ≤ R.G.totalD e K := by
  unfold Local.Edges.totalD
  apply Finset.sum_le_sum
  intro f hf
  exact D_mono (R:=R) (e:=f) hJK hKmeas

/-- On-matching adjacent-term bound.  This is the estimate
`∑_{f∼e}∫_{U_e} k_f ≤ C N^{-10χ}` of `eq:matchpin`: for `e` in the
matching, `angular_window` bounds the two copies' summed `D`-mass on the
full window, and `U` is assumed to lie inside both windows. -/
lemma adjacent_kernel_sum_le (S : Trial A) (sR : R.Stopped) (sS : S.Stopped)
    {e : Edge A.n} {U : Set ℝ} (hUmeas : MeasurableSet U)
    (hUR : U ⊆ Ioc 0 R.P.s) (hUS : U ⊆ Ioc 0 S.P.s)
    (hURwin : U ⊆ R.G.window R.L e) (hUSwin : U ⊆ S.G.window S.L e)
    (hQR : R.N ^ (-(1/3:ℝ)+R.L.nu) ≤ R.G.Q e)
    (hQS : S.N ^ (-(1/3:ℝ)+S.L.nu) ≤ S.G.Q e)
    (hangleR : R.G.angle R.L e) (hangleS : S.G.angle S.L e) :
    (∑ f ∈ R.G.neighbors e, ∫ t in U, R.kernel S f f t) ≤
      4 * (R.N ^ (-10*R.L.chi) + S.N ^ (-10*S.L.chi)) := by
  let N := R.G.neighbors e
  have hUR' : U ⊆ R.P.J := hUR.trans Ioc_subset_Icc_self
  have hUS' : U ⊆ S.P.J := hUS.trans Ioc_subset_Icc_self
  have hURf : ∀ f, U ⊆ (R.G.path f).J := fun f t ht => hUR' ht
  have hUSf : ∀ f, U ⊆ (S.G.path f).J := fun f t ht => hUS' ht
  have hKint : ∀ f ∈ N, IntegrableOn (fun t => R.kernel S f f t) U :=
    fun f hf => R.kernel_int S f f hUR' hUS'
  have hDR : ∀ f ∈ N, IntegrableOn (fun t => (R.G.path f).D t) U :=
    fun f hf => (R.G.path f).interval (hURf f) (R.G.path f).cD
  have hDS : ∀ f ∈ N, IntegrableOn (fun t => (S.G.path f).D t) U :=
    fun f hf => (S.G.path f).interval (hUSf f) (S.G.path f).cD
  have hRsumint : IntegrableOn (fun t => ∑ f ∈ N, (R.G.path f).D t) U :=
    integrable_finsetSum (μ := volume.restrict U) N hDR
  have hSsumint : IntegrableOn (fun t => ∑ f ∈ N, (S.G.path f).D t) U :=
    integrable_finsetSum (μ := volume.restrict U) N hDS
  have hKsumint : IntegrableOn (fun t => ∑ f ∈ N, R.kernel S f f t) U :=
    integrable_finsetSum (μ := volume.restrict U) N hKint
  have hpoint : ∀ t ∈ U, (∑ f ∈ N, R.kernel S f f t) ≤
      4 * ((∑ f ∈ N, (R.G.path f).D t) + (∑ f ∈ N, (S.G.path f).D t)) := by
    intro t ht
    have htR : t ∈ R.P.J := hUR' ht
    have htS : t ∈ S.P.J := hUS' ht
    calc (∑ f ∈ N, R.kernel S f f t)
        ≤ ∑ f ∈ N, 4 * ((R.G.path f).D t + (S.G.path f).D t) := by
          refine Finset.sum_le_sum ?_
          intro f hf
          exact kernel_le_self (R:=R) (S:=S) (e:=f) htR htS
      _ = 4 * ((∑ f ∈ N, (R.G.path f).D t) + (∑ f ∈ N, (S.G.path f).D t)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hRHSint : IntegrableOn (fun t => 4 * ((∑ f ∈ N, (R.G.path f).D t) +
      (∑ f ∈ N, (S.G.path f).D t))) U := (hRsumint.add hSsumint).const_mul 4
  have hle := setIntegral_mono_on hKsumint hRHSint hUmeas hpoint
  have hsumint : (∑ f ∈ N, ∫ t in U, R.kernel S f f t) =
      ∫ t in U, ∑ f ∈ N, R.kernel S f f t := by
    have h := integral_finsetSum (μ := volume.restrict U) N
      (f := fun f t => R.kernel S f f t) hKint
    simpa [IntegrableOn] using h.symm
  have hRtotal : (∫ t in U, ∑ f ∈ N, (R.G.path f).D t) = R.G.totalD e U := by
    rw [integral_finsetSum (μ := volume.restrict U) N (f := fun f t => (R.G.path f).D t) hDR]
    unfold Local.Edges.totalD
    apply Finset.sum_congr rfl
    intro f hf
    unfold Local.Edges.D
    rw [Set.inter_eq_left.mpr (hURf f)]
  have hStotal : (∫ t in U, ∑ f ∈ N, (S.G.path f).D t) = S.G.totalD e U := by
    rw [integral_finsetSum (μ := volume.restrict U) N (f := fun f t => (S.G.path f).D t) hDS]
    unfold Local.Edges.totalD
    apply Finset.sum_congr rfl
    intro f hf
    unfold Local.Edges.D
    rw [Set.inter_eq_left.mpr (hUSf f)]
  have hwinRmeas : MeasurableSet (R.G.window R.L e) := measurableSet_Icc
  have hwinSmeas : MeasurableSet (S.G.window S.L e) := measurableSet_Icc
  have htotR : R.G.totalD e (R.G.window R.L e) ≤ R.N ^ (-10*R.L.chi) :=
    (R.G.angular_window R.L (R.sizes sR) sR.tests hangleR hQR).2.2
  have htotS : S.G.totalD e (S.G.window S.L e) ≤ S.N ^ (-10*S.L.chi) :=
    (S.G.angular_window S.L (S.sizes sS) sS.tests hangleS hQS).2.2
  have hRle : R.G.totalD e U ≤ R.G.totalD e (R.G.window R.L e) :=
    totalD_mono (R:=R) hURwin hwinRmeas
  have hSle : S.G.totalD e U ≤ S.G.totalD e (S.G.window S.L e) :=
    totalD_mono (R:=S) hUSwin hwinSmeas
  calc (∑ f ∈ N, ∫ t in U, R.kernel S f f t)
      = ∫ t in U, ∑ f ∈ N, R.kernel S f f t := hsumint
    _ ≤ ∫ t in U, 4 * ((∑ f ∈ N, (R.G.path f).D t) + (∑ f ∈ N, (S.G.path f).D t)) := hle
    _ = 4 * ((∫ t in U, ∑ f ∈ N, (R.G.path f).D t) +
          (∫ t in U, ∑ f ∈ N, (S.G.path f).D t)) := by
        rw [integral_const_mul, integral_add hRsumint hSsumint]
    _ = 4 * (R.G.totalD e U + S.G.totalD e U) := by rw [hRtotal, hStotal]
    _ ≤ 4 * (R.N ^ (-10*R.L.chi) + S.N ^ (-10*S.L.chi)) := by
        gcongr
        exact hRle.trans htotR
        exact hSle.trans htotS

set_option maxHeartbeats 2500000 in
lemma eventually_offAngle_eighth (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family} (R : Trial A), A.n = n →
      Matches bg A n → R.q = qChoice bg err herr →
      ∀ {e : Edge A.n},
        offAngleMomentBound R e (d2 bg) ≤ R.N ^ (-chiMin bg / 2) / 8 := by
  have hC1 : ∀ᶠ n : ℕ in atTop, 16 * 3456002 ≤ (n:ℝ) ^ (chiMin bg / 2) := by
    have h := eventually_const_mul_rpow_le (c := (16 * 3456002 : ℝ)) (e := 0)
      (e' := chiMin bg / 2) (by have h := chiMin_pos bg; linarith)
    filter_upwards [h] with n hn
    simpa using hn
  have hK1 : ∀ᶠ n : ℕ in atTop,
      16 * 288 * (n:ℝ) ^ (chiMin bg / 160) ≤ (n:ℝ) ^ (chiMin bg / 2) := by
    have h := eventually_const_mul_rpow_le (c := (16 * 288 : ℝ)) (e := chiMin bg / 160)
      (e' := chiMin bg / 2) (by have h := chiMin_pos bg; linarith)
    simpa [mul_assoc] using h
  have hB2 : ∀ᶠ n : ℕ in atTop,
      8 * 1728003 * 288 * (n:ℝ) ^ (-(1:ℝ)/10 + chiMin bg / 800) ≤
        (n:ℝ) ^ (-chiMin bg / 2) := by
    exact eventually_const_mul_rpow_le (c := (8 * 1728003 * 288 : ℝ))
      (e := -(1:ℝ)/10 + chiMin bg / 800) (e' := -chiMin bg / 2)
      (neg_one_tenth_add_chi_div_800_lt_neg_chi_div_2 bg)
  have hB3 : ∀ᶠ n : ℕ in atTop,
      8 * (n:ℝ) ^ (-(lam bg / 1000000)/2) ≤ (n:ℝ) ^ (-chiMin bg / 2) := by
    exact eventually_const_mul_rpow_le (c := (8:ℝ))
      (e := -(lam bg / 1000000)/2) (e' := -chiMin bg / 2)
      (neg_a_half_lt_neg_chi_half bg)
  have hB4a : ∀ᶠ n : ℕ in atTop,
      32 * Real.log (n:ℝ) * (n:ℝ) ^ (-(3:ℝ)/100 + lam bg / 25) ≤
        (n:ℝ) ^ (-chiMin bg / 2) := by
    exact eventually_const_mul_log_mul_rpow_le (c := (32:ℝ))
      (e := -(3:ℝ)/100 + lam bg / 25) (e' := -chiMin bg / 2)
      (by norm_num) (neg_three_hundredths_add_lam_div_25_lt_neg_chi_div_2 bg)
  have hB4b : ∀ᶠ n : ℕ in atTop,
      16 * Real.log (n:ℝ) * (n:ℝ) ^ (-(1 / 1000 : ℝ)) ≤
        (n:ℝ) ^ (-chiMin bg / 2) := by
    exact eventually_const_mul_log_mul_rpow_le (c := (16:ℝ))
      (e := -(1 / 1000 : ℝ)) (e' := -chiMin bg / 2)
      (by norm_num) (neg_one_thousandth_lt_neg_chi_half bg)
  filter_upwards [hC1, hK1, hB2, hB3, hB4a, hB4b,
    eventually_ge_atTop 1, eventually_ge_atTop 3] with
    n hC1 hK1 hB2 hB3 hB4a hB4b hn1 hn3
  intro A R hnA hm hq e
  have hRN : R.N = (n:ℝ) := by
    change (A.n:ℝ) = n
    exact_mod_cast hnA
  rw [← hRN] at hC1 hK1 hB2 hB3 hB4a hB4b
  have hC := L_chi_eq R bg herr hq
  have hA := L_a_eq R bg herr hq
  have hS := L_sigma_eq R bg herr hq
  have hs1 : R.P.s ≤ 1 := by
    have hT : R.P.s ≤ A.T := R.P.duration
    have hAT : A.T = bg.T := hm.2.1
    have hTshort : bg.T < 0.089 := bg.hTshort
    linarith
  have hKnn : 0 ≤ R.K := by
    unfold Trial.K Local.Edges.common
    have : 0 ≤ R.C := by linarith [R.high]
    positivity
  have hK := K_le_pow (bg:=bg) (err:=err) (herr:=herr) (R:=R) (A:=A) (n:=n) hm hq
  have hd2 := d2_le_chi_div_200 bg
  have hKpow : R.K ≤ 288 * R.N ^ (chiMin bg / 800) := by
    refine hK.trans ?_
    apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith)
  have hKN : R.K * R.N ^ (d2 bg) ≤ 288 * R.N ^ (chiMin bg / 160) := by
    calc R.K * R.N ^ (d2 bg)
        ≤ (288 * R.N ^ (chiMin bg / 800)) * R.N ^ (d2 bg) :=
          mul_le_mul_of_nonneg_right hKpow (Real.rpow_nonneg R.nn.le _)
      _ = 288 * (R.N ^ (chiMin bg / 800) * R.N ^ (d2 bg)) := by ring
      _ = 288 * R.N ^ (chiMin bg / 800 + d2 bg) := by rw [← Real.rpow_add R.nn]
      _ ≤ 288 * R.N ^ (chiMin bg / 160) := by
          apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith)
  have hZ : (R.G.path e).Z ≤ Real.log R.N := by
    have hA0 : (R.G.path e).A₀ ≤ 1 := (R.G.path e).cost_one
    have hlog : 0 ≤ Real.log R.N := Real.log_nonneg R.one
    have hZeq : (R.G.path e).Z = (R.G.path e).A₀ * Real.log R.N := by rfl
    rw [hZeq]
    exact mul_le_of_le_one_left hlog hA0
  have hΔ : R.G.Δ = R.N ^ (-(3:ℝ)/100) := by
    unfold Local.Edges.Δ Trial.N
    congr 1
    norm_num
  have hC1χ := hC1
  rw [← hC] at hC1χ
  have hK1χ := hK1
  rw [← hC] at hK1χ
  have hKNχ := hKN
  rw [← hC] at hKNχ
  have hKpowχ := hKpow
  rw [← hC] at hKpowχ
  have hB2χ := hB2
  rw [← hC] at hB2χ
  have hB3a := hB3
  rw [← hA, ← hC] at hB3a
  have hSig4 : 4 * R.L.sigma = lam bg / 25 := by
    rw [hS]
    ring
  have hB4aχ := hB4a
  rw [← hSig4, ← hC] at hB4aχ
  have hB4bχ := hB4b
  rw [← hC] at hB4bχ
  have h4a : 2 * Real.log R.N * R.N ^ (-(3:ℝ)/100 + 4 * R.L.sigma) ≤
      R.N ^ (-R.L.chi / 2) / 16 := by linarith
  have h4b : Real.log R.N * R.N ^ (-(1 / 1000 : ℝ)) ≤
      R.N ^ (-R.L.chi / 2) / 16 := by linarith
  let B1 : ℝ := (3456002 + R.K * R.N ^ (d2 bg)) * R.N ^ (-R.L.chi)
  let B2 : ℝ := R.P.s * (1728003 * R.K * R.N ^ (-(1:ℝ)/10))
  let B3 : ℝ := R.P.s * R.N ^ (-R.L.a / 2)
  let B4 : ℝ := (R.G.path e).Z * (2 * R.G.Δ * R.N ^ (4 * R.L.sigma) +
    R.P.s * R.N ^ (-(1 / 1000 : ℝ)))
  let T : ℝ := R.N ^ (-R.L.chi / 2) / 8
  have h1 : B1 ≤ T := offAngle_term1_le (N:=R.N) (K:=R.K) (χ:=R.L.chi)
    (d₂:=d2 bg) R.one hC1χ hK1χ hKNχ
  have h2 : B2 ≤ T := offAngle_term2_le (N:=R.N) (K:=R.K) (s:=R.P.s) (χ:=R.L.chi)
    R.one hs1 hKnn hKpowχ hB2χ
  have h3 : B3 ≤ T := offAngle_term3_le (N:=R.N) (s:=R.P.s) (a:=R.L.a) (χ:=R.L.chi)
    R.one hs1 hB3a
  have h4 : B4 ≤ T := offAngle_term4_le (N:=R.N) (s:=R.P.s) (Z:=(R.G.path e).Z)
    (Δ:=R.G.Δ) (σ:=R.L.sigma) (χ:=R.L.chi) R.one hs1 R.P.origin hZ
    (Real.log_nonneg R.one) hΔ h4a h4b
  have hmax : max B1 (max B2 (max B3 B4)) ≤ T :=
    offAngle_moment_max_le h1 h2 h3 h4
  have hbound : offAngleMomentBound R e (d2 bg) ≤ R.N ^ (-R.L.chi / 2) / 8 := by
    unfold offAngleMomentBound
    exact hmax
  simpa [hC] using hbound

lemma eventually_offAngleMomentBound_le (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family} (R : Trial A), A.n = n →
      Matches bg A n → R.q = qChoice bg err herr →
      ∀ {e : Edge A.n},
        offAngleMomentBound R e (d2 bg) ≤ R.N ^ (-chiMin bg / 2) := by
  filter_upwards [eventually_offAngle_eighth bg herr] with n hn
  intro A R he hm hq e
  have h := hn R he hm hq (e := e)
  linarith [Real.rpow_nonneg R.nn.le (-chiMin bg / 2)]

end
end NewtonI.Physical.Trial
