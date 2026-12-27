import NewtonI.Pins.Resample
import NewtonI.Pins.Uniform
import NewtonI.Outreach.Active
import NewtonI.Passage.Boosted

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Passage
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights
namespace Arc
variable (P : Arc)

lemma r_cont : ContinuousOn P.r P.J₀ := P.orbit.cy.norm

lemma theta_prod : P.θ = ((P.n : ℝ) * P.p * P.Q ^ 2)⁻¹ := by
  have hn : (P.n : ℝ) ≠ 0 := by exact_mod_cast P.sample.ne'
  unfold θ m
  field_simp [hn, P.pp.ne', P.QQ.ne']

/-- `Q √θ = (n p)^{-1/2}`. -/
lemma scale_product :
    P.Q * Real.sqrt P.θ = ((P.n : ℝ) * P.p) ^ (-(1 : ℝ) / 2) := by
  have hn : 0 < (P.n : ℝ) := by exact_mod_cast P.sample
  have hnp : 0 < (P.n : ℝ) * P.p := mul_pos hn P.pp
  rw [P.theta_prod, Real.sqrt_inv,
    Real.sqrt_mul (mul_nonneg hn.le P.pp.le), Real.sqrt_sq P.QQ.le]
  have hs : 0 < Real.sqrt ((P.n : ℝ) * P.p) := Real.sqrt_pos.mpr hnp
  have hmul : P.Q * (Real.sqrt ((P.n : ℝ) * P.p) * P.Q)⁻¹ =
      (Real.sqrt ((P.n : ℝ) * P.p))⁻¹ := by
    field_simp [P.QQ.ne', hs.ne']
  rw [hmul, Real.sqrt_eq_rpow, ← Real.rpow_neg hnp.le]
  congr 1
  ring

lemma deep_speed (hd : 1 ≤ P.θ) : P.V ≤ 2 * P.C * Real.sqrt P.θ := by
  have hV : 0 ≤ P.V := P.V_pos.le
  have hC : 0 ≤ P.C := by linarith [P.C_large]
  have hs := Real.sqrt_le_sqrt (P.deep_V hd)
  rw [Real.sqrt_sq hV] at hs
  refine hs.trans_eq ?_
  rw [show (4 : ℝ) * P.C ^ 2 * P.θ = (2 * P.C) ^ 2 * P.θ by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Last time at or before closest approach where the radius is at least `2p`. -/
lemma last_traverse (hd : 1 ≤ P.θ) :
    ∃ t0 ∈ Icc (0 : ℝ) P.τ,
      P.r t0 = 2 * P.p ∧
      (∀ t ∈ Ioc t0 P.τ, P.r t < 2 * P.p) ∧
      P.p / (P.V * P.Q) ≤ P.τ - t0 ∧
      P.τ - t0 ≤ 241 * P.h := by
  let I := Icc (0 : ℝ) P.τ
  let S := I ∩ {t | 2 * P.p ≤ P.r t}
  have hI : I ⊆ P.J₀ := Icc_subset_Icc le_rfl P.nearest.2
  have hrI : ContinuousOn P.r I := P.r_cont.mono hI
  have hclosed : IsClosed S :=
    hrI.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h0 : (0 : ℝ) ∈ S :=
    ⟨⟨le_rfl, P.nearest.1⟩, (P.deep_start hd).le⟩
  have hbdd : BddAbove S := ⟨P.τ, fun _ ht => ht.1.2⟩
  let t0 := sSup S
  have ht0 : t0 ∈ S := hclosed.csSup_mem ⟨0, h0⟩ hbdd
  have hle : 2 * P.p ≤ P.r t0 := ht0.2
  have ht0lt : t0 < P.τ := by
    refine lt_of_le_of_ne ht0.1.2 ?_
    intro he
    have hr : P.r t0 = P.p := by rw [he]
    linarith [P.pp, hle, hr]
  have hEq : P.r t0 = 2 * P.p := by
    refine le_antisymm ?_ hle
    by_contra! hgt
    have hε : 0 < P.r t0 - 2 * P.p := sub_pos.mpr hgt
    have hcw : ContinuousWithinAt P.r I t0 := hrI t0 ht0.1
    rw [Metric.continuousWithinAt_iff] at hcw
    obtain ⟨δ, hδ, hball⟩ := hcw _ hε
    let t1 := min P.τ (t0 + δ / 2)
    have ht1I : t1 ∈ I :=
      ⟨(ht0.1.1.trans (le_min ht0.1.2 (le_add_of_nonneg_right (by positivity)))),
        min_le_left _ _⟩
    have hdist : dist t1 t0 < δ := by
      have ht1ge : t0 ≤ t1 := le_min ht0lt.le (le_add_of_nonneg_right (by positivity))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht1ge)]
      have : t1 - t0 ≤ δ / 2 := by
        have : t1 ≤ t0 + δ / 2 := min_le_right _ _
        linarith
      linarith
    have hnear := hball ht1I hdist
    rw [Real.dist_eq] at hnear
    have hr1 : 2 * P.p < P.r t1 := by
      have := abs_lt.mp hnear
      linarith
    have ht1S : t1 ∈ S := ⟨ht1I, hr1.le⟩
    have ht1le : t1 ≤ t0 := le_csSup hbdd ht1S
    have ht1gt : t0 < t1 := by
      have : t0 < t0 + δ / 2 := by linarith
      exact lt_min ht0lt this
    linarith
  refine ⟨t0, ht0.1, hEq, ?_, ?_, ?_⟩
  · intro t ht
    by_contra hge
    have htI : t ∈ I :=
      ⟨(ht0.1.1.trans ht.1.le), ht.2⟩
    have htS : t ∈ S := ⟨htI, le_of_not_gt hge⟩
    exact (not_le_of_gt ht.1) (le_csSup hbdd htS)
  · have hrad := P.radius_inc (hI ht0.1)
    have habs : |t0 - P.τ| = P.τ - t0 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht0.1.2)]
    rw [habs, hEq] at hrad
    have hVQ : 0 < P.V * P.Q := mul_pos P.V_pos P.QQ
    have : P.p ≤ P.V * P.Q * (P.τ - t0) := by linarith
    rw [div_le_iff₀ hVQ]
    linarith
  · have hrad := (P.radial_comparable (hI ht0.1)).1
    have habs : |t0 - P.τ| = P.τ - t0 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht0.1.2)]
    rw [habs, hEq] at hrad
    have hQ := P.QQ
    have : P.Q * (P.τ - t0) ≤ 241 * P.p := by linarith
    have hh : P.h = P.p / P.Q := rfl
    rw [hh, ← mul_div_assoc, le_div_iff₀ hQ]
    linarith

end Arc
end
end NewtonI.Passage

namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

open Cover Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical

variable {A : Cover.Family} (R : Trial A) {e : Edge A.n}

lemma arc_r (s : R.Stopped) (h : R.passing e) :
    (R.arc s h).r = (R.G.path e).r :=
  congrArg Pulse.r (R.signal s h)

lemma arc_s (s : R.Stopped) (h : R.passing e) :
    (R.arc s h).s = (R.G.path e).s :=
  congrArg Pulse.s (R.signal s h)

lemma arc_q (s : R.Stopped) (h : R.passing e) :
    (R.arc s h).qAt = (R.G.path e).q :=
  congrArg Pulse.q (R.signal s h)

lemma arc_tau (s : R.Stopped) (h : R.passing e) :
    (R.arc s h).τ = R.G.τ e := rfl

lemma arc_p (s : R.Stopped) (h : R.passing e) :
    (R.arc s h).p = R.G.p e := by
  change (R.arc s h).r (R.arc s h).τ = (R.G.path e).r (R.G.τ e)
  rw [R.arc_r s h, R.arc_tau s h]

lemma arc_C (s : R.Stopped) (h : R.passing e) :
    (R.arc s h).C = (6 + 2 * A.H) * (2 * A.M) := rfl

lemma path_Z (e : Edge A.n) : (R.G.path e).Z = R.Z := by
  change (R.G.path e).A₀ * Real.log (R.G.path e).N = R.P.a.A₀ * Real.log R.N
  have hA : (R.G.path e).A₀ = R.P.a.A₀ := rfl
  have hN : (R.G.path e).N = R.N := rfl
  rw [hA, hN]

/-- Start of the last traverse from `2p` to `p`. -/
def traverseStart (s : R.Stopped) (hd : R.deep e) : ℝ :=
  ((R.arc s hd.1).last_traverse (by
    rw [R.arc_theta s hd.1]; exact hd.2)).choose

lemma traverseStart_spec (s : R.Stopped) (hd : R.deep e) :
    let P := R.arc s hd.1
    let t0 := R.traverseStart s hd
    t0 ∈ Icc (0 : ℝ) P.τ ∧ P.r t0 = 2 * P.p ∧
      (∀ t ∈ Ioc t0 P.τ, P.r t < 2 * P.p) ∧
      P.p / (P.V * P.Q) ≤ P.τ - t0 ∧
      P.τ - t0 ≤ 241 * P.h :=
  ((R.arc s hd.1).last_traverse (by
    rw [R.arc_theta s hd.1]; exact hd.2)).choose_spec

/-- Last traverse `𝒥_h` from `2p` to `p`. -/
def traverse (s : R.Stopped) (hd : R.deep e) : Set ℝ :=
  Icc (R.traverseStart s hd) (R.G.τ e)

lemma traverse_meas (s : R.Stopped) (hd : R.deep e) :
    MeasurableSet (R.traverse s hd) :=
  measurableSet_Icc

lemma traverse_subset (s : R.Stopped) (hd : R.deep e) :
    R.traverse s hd ⊆ Icc (0 : ℝ) R.P.s := by
  intro t ht
  have hs := R.traverseStart_spec s hd
  have hτ : R.G.τ e ∈ Icc (0 : ℝ) R.P.s := R.G.nearest e
  exact ⟨hs.1.1.trans ht.1, ht.2.trans hτ.2⟩

lemma traverse_radius (s : R.Stopped) (hd : R.deep e) {t : ℝ}
    (ht : t ∈ R.traverse s hd) :
    (R.G.path e).r t ≤ 2 * R.G.p e := by
  have hs := R.traverseStart_spec s hd
  have hr := R.arc_r s hd.1
  have hp := R.arc_p s hd.1
  by_cases he : t = R.traverseStart s hd
  · rw [he, ← hr, ← hp, hs.2.1]
  · have ht' : t ∈ Ioc (R.traverseStart s hd) (R.arc s hd.1).τ := by
      rw [R.arc_tau s hd.1]
      exact ⟨lt_of_le_of_ne ht.1 (Ne.symm he), ht.2⟩
    have := (hs.2.2.1 t ht').le
    rw [← hr, ← hp]
    exact this

lemma traverse_length (s : R.Stopped) (hd : R.deep e) :
    (R.arc s hd.1).p / ((R.arc s hd.1).V * (R.arc s hd.1).Q) ≤
      R.G.τ e - R.traverseStart s hd := by
  have hs := R.traverseStart_spec s hd
  simpa [R.arc_tau s hd.1] using hs.2.2.2.1

lemma traverse_span (s : R.Stopped) (hd : R.deep e) :
    R.G.τ e - R.traverseStart s hd ≤ 241 * R.G.h e := by
  have hs := R.traverseStart_spec s hd
  have hh : (R.arc s hd.1).h = R.G.h e := by
    change (R.arc s hd.1).p / (R.arc s hd.1).Q = R.G.p e / R.G.Q e
    rw [R.arc_p s hd.1, R.arc_Q s hd.1]
  simpa [R.arc_tau s hd.1, hh] using hs.2.2.2.2

/-- Density constant `c₁ = 1/(2C)` of the passage. -/
def newtimeC (s : R.Stopped) (hd : R.deep e) : ℝ :=
  1 / (2 * (R.arc s hd.1).C)

lemma newtimeC_pos (s : R.Stopped) (hd : R.deep e) : 0 < R.newtimeC s hd := by
  have : 0 < (R.arc s hd.1).C := by linarith [(R.arc s hd.1).C_large]
  unfold newtimeC
  positivity

def newtimeScale (e : Edge A.n) : ℝ :=
  (R.N * R.G.p e) ^ (-(1 : ℝ) / 2)

lemma newtimeScale_pos (e : Edge A.n) : 0 < R.newtimeScale e :=
  Real.rpow_pos_of_pos (mul_pos R.nn (R.G.pp e)) _

def newtimeDensity (s : R.Stopped) (hd : R.deep e) : ℝ :=
  R.newtimeScale e / (R.newtimeC s hd * R.G.p e)

lemma newtimeDensity_pos (s : R.Stopped) (hd : R.deep e) :
    0 < R.newtimeDensity s hd :=
  div_pos (R.newtimeScale_pos e)
    (mul_pos (R.newtimeC_pos s hd) (R.G.pp e))

/-- Replacement measure of `eq:newtime`. -/
def newtimeMeasure (s : R.Stopped) (hd : R.deep e) : Measure ℝ :=
  ENNReal.ofReal (R.newtimeDensity s hd) • volume.restrict (R.traverse s hd)

lemma traverse_deep_length (s : R.Stopped) (hd : R.deep e) :
    R.G.p e / (2 * (R.arc s hd.1).C * R.newtimeScale e) ≤
      R.G.τ e - R.traverseStart s hd := by
  let P := R.arc s hd.1
  have hθ : 1 ≤ P.θ := by rw [R.arc_theta s hd.1]; exact hd.2
  have hlen := R.traverse_length s hd
  have hV := P.deep_speed hθ
  have hQ := P.QQ
  have hC : 0 < P.C := by linarith [P.C_large]
  have hsθ : 0 < Real.sqrt P.θ := Real.sqrt_pos.mpr P.θ_pos
  have hden : P.V * P.Q ≤ 2 * P.C * (P.Q * Real.sqrt P.θ) := by
    have := mul_le_mul_of_nonneg_right hV hQ.le
    convert this using 1
    ring
  have hscale : P.Q * Real.sqrt P.θ = R.newtimeScale e := by
    rw [P.scale_product]
    change ((P.n : ℝ) * P.p) ^ (-(1 : ℝ) / 2) = (R.N * R.G.p e) ^ (-(1 : ℝ) / 2)
    rw [R.arc_p s hd.1]
    rfl
  have hp := P.pp
  have hpos : 0 < P.V * P.Q := mul_pos P.V_pos hQ
  have hcmp : P.p / (2 * P.C * R.newtimeScale e) ≤ P.p / (P.V * P.Q) := by
    apply div_le_div_of_nonneg_left hp.le hpos
    rw [← hscale]
    exact hden
  have := hcmp.trans hlen
  simpa [P, R.arc_p s hd.1] using this

/-- The replacement measure has mass at least one. -/
lemma newtime_mass (s : R.Stopped) (hd : R.deep e) :
    1 ≤ (R.newtimeMeasure s hd).real univ := by
  have hstart := (R.traverseStart_spec s hd).1
  have hle : R.traverseStart s hd ≤ R.G.τ e := hstart.2
  have hvol : volume.real (R.traverse s hd) =
      R.G.τ e - R.traverseStart s hd :=
    Real.volume_real_Icc_of_le hle
  have hdens := (R.newtimeDensity_pos s hd).le
  have hmass :
      (R.newtimeMeasure s hd).real univ =
        R.newtimeDensity s hd * volume.real (R.traverse s hd) := by
    rw [newtimeMeasure, measureReal_ennreal_smul_apply]
    simp [measureReal_restrict_apply_univ, ENNReal.toReal_ofReal hdens]
  rw [hmass, hvol]
  have hlen := R.traverse_deep_length s hd
  have hp := R.G.pp e
  have hC : 0 < (R.arc s hd.1).C := by linarith [(R.arc s hd.1).C_large]
  have hsc := R.newtimeScale_pos e
  have hc := R.newtimeC_pos s hd
  have hprod :
      R.newtimeDensity s hd *
          (R.G.p e / (2 * (R.arc s hd.1).C * R.newtimeScale e)) = 1 := by
    unfold newtimeDensity newtimeC
    field_simp [hp.ne', hC.ne', hsc.ne']
  have := mul_le_mul_of_nonneg_left hlen hdens
  rw [hprod] at this
  exact this

lemma traverse_centre (s : R.Stopped) (hd : R.deep e) {t : ℝ}
    (ht : t ∈ R.traverse s hd) {M : ℝ}
    (hM : 241 ≤ M) :
    |t - R.G.τ e| ≤ M * (R.G.path e).width (R.G.τ e) := by
  have hspan := R.traverse_span s hd
  have hstart := (R.traverseStart_spec s hd).1
  have hdist : |t - R.G.τ e| ≤ R.G.τ e - R.traverseStart s hd := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith [ht.1]
  have hw : (R.G.path e).width (R.G.τ e) = R.G.h e := rfl
  rw [hw]
  have hh := R.G.hh e
  have : |t - R.G.τ e| ≤ 241 * R.G.h e := hdist.trans hspan
  exact this.trans (mul_le_mul_of_nonneg_right hM hh.le)

lemma traverse_point_raw (s : R.Stopped) (hd : R.deep e) {t : ℝ}
    (ht : t ∈ R.traverse s hd) :
    (R.G.path e).r t * (R.G.path e).q t ≤
      4 * (R.arc s hd.1).C * (R.G.p e * R.newtimeScale e) := by
  let P := R.arc s hd.1
  have hθ : 1 ≤ P.θ := by rw [R.arc_theta s hd.1]; exact hd.2
  have htJ : t ∈ P.J₀ := by
    have := R.traverse_subset s hd ht
    change t ∈ Icc (0 : ℝ) P.s
    rwa [R.arc_s s hd.1]
  have hr := R.traverse_radius s hd ht
  have hq := (P.speed_scale htJ).2
  have hV := P.deep_speed hθ
  have hq' : P.qAt t ≤ 2 * P.C * Real.sqrt P.θ * P.Q := by
    have := hq.trans (mul_le_mul_of_nonneg_right hV P.QQ.le)
    convert this using 1
  have hscale : P.Q * Real.sqrt P.θ = R.newtimeScale e := by
    rw [P.scale_product]
    change ((P.n : ℝ) * P.p) ^ (-(1 : ℝ) / 2) = _
    rw [R.arc_p s hd.1]
    rfl
  have hr' : P.r t ≤ 2 * P.p := by
    rw [R.arc_r s hd.1, R.arc_p s hd.1]
    exact hr
  have hqpos : 0 ≤ P.qAt t := by
    have htP : t ∈ (R.G.path e).J := by
      change t ∈ Icc (0 : ℝ) (R.G.path e).s
      rwa [← R.arc_s s hd.1]
    have hqeq : P.qAt t = (R.G.path e).q t := congrFun (R.arc_q s hd.1) t
    rw [hqeq]
    exact ((R.G.path e).qq htP).le
  have hprod : P.r t * P.qAt t ≤
      2 * P.p * (2 * P.C * (P.Q * Real.sqrt P.θ)) := by
    have hr0 : 0 ≤ P.r t := (P.rr htJ).le
    have := mul_le_mul hr' hq' hqpos (by positivity)
    convert this using 1
    ring
  rw [hscale] at hprod
  have := hprod
  rw [R.arc_r s hd.1, R.arc_q s hd.1, R.arc_p s hd.1] at this
  convert this using 1
  ring

lemma traverse_clip (s : R.Stopped) (hd : R.deep e) {t : ℝ}
    (ht : t ∈ R.traverse s hd) :
    (R.G.path e).clip t = t :=
  (R.G.path e).clip_eq (R.traverse_subset s hd ht)

lemma scale_eq_Q_sqrt (s : R.Stopped) (hd : R.deep e) :
    R.newtimeScale e = R.G.Q e * Real.sqrt (R.G.θ e) := by
  have h := (R.arc s hd.1).scale_product
  rw [R.arc_Q s hd.1, R.arc_theta s hd.1, R.arc_p s hd.1] at h
  exact h.symm

/-- Point-scale holds on the last traverse once the comparison constant is absorbed. -/
lemma traverse_not_point (s : R.Stopped) (hd : R.deep e) {t : ℝ}
    (ht : t ∈ R.traverse s hd) {bg : Background}
    (hC : 4 * (R.arc s hd.1).C * Real.sqrt 41 * R.C ^ 3 *
        Real.sqrt (R.G.θ e) ≤ R.N ^ d2 bg) :
    t ∉ R.pointBad e (d2 bg) := by
  have hi : R.G.isolated R.L e := hd.1.1
  let U := R.uniform s hi
  have hNpath : (R.G.path e).N = R.N := rfl
  have hcap : R.G.w e ≤
      41 * R.C ^ 6 * (R.N⁻¹ / (R.G.p e ^ 2 * R.G.Q e ^ 2)) := by
    simpa [Pulse.amp, Pulse.m, Pulse.N, hNpath] using U.weight_cap
  have hw := R.G.ww e
  have hp := R.G.pp e
  have hQ := R.G.QQ e
  have hN := R.nn
  have hCpos : 0 < R.C := by linarith [R.large]
  have hden : 0 < Real.sqrt 41 * R.C ^ 3 := by positivity
  have hsw : 0 < Real.sqrt (R.G.w e) := Real.sqrt_pos.mpr hw
  have hsN : 0 < Real.sqrt R.N := Real.sqrt_pos.mpr hN
  have hpQ : 0 < R.G.p e * R.G.Q e := mul_pos hp hQ
  have hsqrtCap : Real.sqrt (R.G.w e) ≤
      Real.sqrt 41 * R.C ^ 3 * Real.sqrt R.N⁻¹ / (R.G.p e * R.G.Q e) := by
    have hs := Real.sqrt_le_sqrt hcap
    have hC6 : Real.sqrt (R.C ^ 6) = R.C ^ 3 := by
      rw [show R.C ^ 6 = (R.C ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hCpos.le _)]
    have hA : Real.sqrt (R.N⁻¹ / (R.G.p e ^ 2 * R.G.Q e ^ 2)) =
        Real.sqrt R.N⁻¹ / (R.G.p e * R.G.Q e) := by
      rw [Real.sqrt_div (inv_nonneg.mpr hN.le), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hp.le, Real.sqrt_sq hQ.le]
    refine hs.trans_eq ?_
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 41 * R.C ^ 6),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (41 : ℝ)), hC6, hA]
    ring
  have hraw := R.traverse_point_raw s hd ht
  have hscale := R.scale_eq_Q_sqrt s hd
  have hprod : (R.G.path e).r t * (R.G.path e).q t ≤
      4 * (R.arc s hd.1).C * (R.G.p e * R.G.Q e) * Real.sqrt (R.G.θ e) := by
    refine hraw.trans_eq ?_
    rw [hscale]
    ring
  have hlow :
      R.N ^ d2 bg * (R.G.p e * R.G.Q e) / (Real.sqrt 41 * R.C ^ 3) ≤
        R.N ^ (-(1 : ℝ) / 2 + d2 bg) * (R.G.w e) ^ (-(1 : ℝ) / 2) := by
    have hinvw : (R.G.w e) ^ (-(1 : ℝ) / 2) = (Real.sqrt (R.G.w e))⁻¹ := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg hw.le,
        ← Real.sqrt_eq_rpow]
    have hNhalf : R.N ^ (-(1 : ℝ) / 2) = (Real.sqrt R.N)⁻¹ := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg hN.le,
        ← Real.sqrt_eq_rpow]
    rw [hinvw, Real.rpow_add hN, hNhalf]
    have hbase :
        (R.G.p e * R.G.Q e) / (Real.sqrt 41 * R.C ^ 3) ≤
          (Real.sqrt R.N)⁻¹ / Real.sqrt (R.G.w e) := by
      rw [div_le_div_iff₀ hden hsw]
      have := (le_div_iff₀ hpQ).mp hsqrtCap
      have hmul : Real.sqrt (R.G.w e) * (R.G.p e * R.G.Q e) ≤
          Real.sqrt 41 * R.C ^ 3 * (Real.sqrt R.N)⁻¹ := by
        simpa [Real.sqrt_inv, mul_comm, mul_left_comm, mul_assoc] using this
      have hgoal :
          (R.G.p e * R.G.Q e) * Real.sqrt (R.G.w e) ≤
            (Real.sqrt R.N)⁻¹ * (Real.sqrt 41 * R.C ^ 3) := by
        convert hmul using 1 <;> ring
      exact hgoal
    have hd2nn : 0 ≤ R.N ^ d2 bg := Real.rpow_nonneg hN.le _
    have hmuld := mul_le_mul_of_nonneg_left hbase hd2nn
    have hL : R.N ^ d2 bg * (R.G.p e * R.G.Q e) / (Real.sqrt 41 * R.C ^ 3) =
        R.N ^ d2 bg * ((R.G.p e * R.G.Q e) / (Real.sqrt 41 * R.C ^ 3)) := by ring
    have hR : (Real.sqrt R.N)⁻¹ * R.N ^ d2 bg * (Real.sqrt (R.G.w e))⁻¹ =
        R.N ^ d2 bg * ((Real.sqrt R.N)⁻¹ / Real.sqrt (R.G.w e)) := by ring
    rw [hL, hR]
    exact hmuld
  have hleft :
      4 * (R.arc s hd.1).C * (R.G.p e * R.G.Q e) * Real.sqrt (R.G.θ e) ≤
        R.N ^ d2 bg * (R.G.p e * R.G.Q e) / (Real.sqrt 41 * R.C ^ 3) := by
    rw [le_div_iff₀ hden]
    have := mul_le_mul_of_nonneg_right hC hpQ.le
    convert this using 1
    ring
  have hthr := hprod.trans (hleft.trans hlow)
  have hclip := R.traverse_clip s hd ht
  intro hbad
  have hgt : R.N ^ (-(1 : ℝ) / 2 + d2 bg) * (R.G.w e) ^ (-(1 : ℝ) / 2) <
      (R.G.path e).r t * (R.G.path e).q t := by
    simpa [pointBad, Pulse.out, hclip] using hbad
  exact (not_lt_of_ge hthr) hgt

lemma traverse_time (s : R.Stopped) (hd : R.deep e) {t : ℝ}
    (ht : t ∈ R.traverse s hd) : t ≤ A.T :=
  (R.traverse_subset s hd ht).2.trans R.P.duration

lemma Csp_ge_two : (2 : ℝ) ≤ R.Csp := by
  unfold Csp
  linarith [R.big_vel]

end
end NewtonI.Physical.Trial

namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000

open Trial Cover Pair Weights Particles Prefix Passage Filter
open scoped Topology

def arcConst (bg : Background) : ℝ := (6 + 2 * bg.H) * (2 * bg.M)

lemma arcConst_pos (bg : Background) : 0 < arcConst bg := by
  unfold arcConst
  have := bg.hH
  have := bg.hM
  positivity

attribute [local irreducible] seedPower seedAlphaCap seedLamCap seedLimit seedEta

lemma newtime_numeric (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      (241 : ℝ) ≤ (n : ℝ) ^ d2 bg ∧
      (241 : ℝ) ≤ ((n : ℝ) ^ kappa bg err) ^ centrePow bg ∧
      (n : ℝ) ^ (-cf bg err / 2) ≤ 2 ∧
      4 * arcConst bg * Real.sqrt 41 *
          (n : ℝ) ^ (3 * kappa bg err * (Settings.power bg.p : ℝ) +
            df bg err / 2) ≤
        (n : ℝ) ^ d2 bg := by
  have hd := d2_pos bg
  have hκ := kappa_pos bg herr
  have hpow : 0 < kappa bg err * (centrePow bg : ℝ) := by
    have : 0 < (centrePow bg : ℝ) := by
      unfold centrePow
      positivity
    positivity
  have hcf := cf_pos bg herr
  have hgap : 3 * kappa bg err * (Settings.power bg.p : ℝ) + df bg err / 2 <
      d2 bg := by
    have hbud := kappa_pin_budget bg herr
    have hdf : df bg err = kappa bg err / (2 * Cf) := rfl
    have hCf : (10 : ℝ) ≤ Cf := le_max_right _ _
    have hκsmall : kappa bg err < d2 bg / (4 * 13 * (Settings.power bg.p : ℝ)) :=
      (kappa_lt_cap bg herr).trans_le (min_le_left _ _)
    have h3 : 3 * kappa bg err * (Settings.power bg.p : ℝ) <
        (3 / 13) * (d2 bg / 4) := by
      have heq : 3 * kappa bg err * (Settings.power bg.p : ℝ) =
          (3 / 13) * (13 * (Settings.power bg.p : ℝ) * kappa bg err) := by ring
      rw [heq]
      exact mul_lt_mul_of_pos_left hbud (by norm_num)
    have hdf2 : df bg err / 2 ≤ kappa bg err / 40 := by
      rw [hdf]
      have hCfpos : 0 < Cf := Cf_pos
      field_simp
      nlinarith
    have hκd2 : kappa bg err < d2 bg := by
      have hpow1 : (1 : ℝ) ≤ Settings.power bg.p := by
        unfold Settings.power
        exact_mod_cast (show 1 ≤ 2 * bg.p + 40 by omega)
      have hden : (1 : ℝ) ≤ 4 * 13 * (Settings.power bg.p : ℝ) := by nlinarith
      have : d2 bg / (4 * 13 * (Settings.power bg.p : ℝ)) ≤ d2 bg :=
        div_le_self hd.le hden
      exact hκsmall.trans_le this
    have : (3 / 13) * (d2 bg / 4) + d2 bg / 40 < d2 bg := by
      have hd0 := hd
      nlinarith
    linarith
  have gapPos : 0 < d2 bg - (3 * kappa bg err * (Settings.power bg.p : ℝ) + df bg err / 2) :=
    sub_pos.mpr hgap
  have hK : 0 < 4 * arcConst bg * Real.sqrt 41 := by
    have := arcConst_pos bg
    positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hd).eventually_ge_atTop 241),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hpow).eventually_ge_atTop 241),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (half_pos hcf)).eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop gapPos).eventually_ge_atTop
        (4 * arcConst bg * Real.sqrt 41)),
    eventually_ge_atTop 3] with n h241 hb hcf2 hconst hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨h241, ?_, ?_, ?_⟩
  · have hbpos : 0 < (n : ℝ) ^ kappa bg err := Real.rpow_pos_of_pos hN _
    have : ((n : ℝ) ^ kappa bg err) ^ centrePow bg =
        (n : ℝ) ^ (kappa bg err * (centrePow bg : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    rwa [this]
  · have : (n : ℝ) ^ (-cf bg err / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    exact this.trans (by norm_num)
  · have hpoweq :
        (n : ℝ) ^ (3 * kappa bg err * (Settings.power bg.p : ℝ) + df bg err / 2) *
          (n : ℝ) ^ (d2 bg - (3 * kappa bg err * (Settings.power bg.p : ℝ) +
            df bg err / 2)) =
          (n : ℝ) ^ d2 bg := by
      rw [← Real.rpow_add hN]
      ring_nf
    have hmul := mul_le_mul_of_nonneg_left hconst
      (Real.rpow_nonneg hN.le
        (3 * kappa bg err * (Settings.power bg.p : ℝ) + df bg err / 2))
    have hgoal :
        4 * arcConst bg * Real.sqrt 41 *
            (n : ℝ) ^ (3 * kappa bg err * (Settings.power bg.p : ℝ) +
              df bg err / 2) ≤
          (n : ℝ) ^ d2 bg := by
      have := hmul.trans_eq hpoweq
      convert this using 1
      ring
    exact hgoal

/-- Single-seed replacement on a deep passage: mass at least one, and every
time of the last traverse obeys centre, point-scale, and the speed cut. -/
lemma newtime_uniform (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr →
        ∀ hs : R.Stopped, R.traceSize →
        ∀ e : Edge A.n, ∀ hd : R.deep e,
          R.N ^ (1 / 3 : ℝ) / (R.G.path e).L ^ 2 ≤ R.G.w e →
          1 ≤ (R.newtimeMeasure hs hd).real univ ∧
          ∀ t ∈ R.traverse hs hd,
            t ≤ A.T ∧
            t ∉ R.pointBad e (d2 bg) ∧
            |t - R.G.τ e| ≤ R.N ^ d2 bg * (R.G.path e).width (R.G.τ e) ∧
            |t - R.G.τ e| ≤
              A.b ^ centrePow bg * (R.G.path e).width (R.G.τ e) ∧
            (R.G.w e ≤ R.N ^ (7 / 10 : ℝ) → t ∉ R.speedBad e) := by
  filter_upwards [newtime_numeric bg herr, deep_weight_eventual bg herr,
    eventually_ge_atTop 3] with n hnum hdeep hn
  intro A hnA hm R hq hs ht e hd hw
  have hmass := R.newtime_mass hs hd
  refine ⟨hmass, ?_⟩
  intro t htr
  have hN : R.N = (n : ℝ) := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  have hArc : (R.arc hs hd.1).C = arcConst bg := by
    rw [R.arc_C hs hd.1, hm.2.2.1, hm.2.2.2.1]
    rfl
  have hp : profilePower A = bg.p := profile_eq_bg (A := A) hm.2.1 hm.2.2.1
  have hb : A.b = R.N ^ kappa bg err := by
    rw [R.scale, hq]
    rfl
  have hCpow : R.C ^ 3 = R.N ^ (3 * kappa bg err * (Settings.power bg.p : ℝ)) := by
    have hC : R.C = A.b ^ Settings.power bg.p := by
      change R.q.C (profilePower A) A.n = _
      rw [Settings.C, hp, R.scale]
    rw [hC, hb, ← pow_mul, ← Real.rpow_natCast (R.N ^ kappa bg err),
      ← Real.rpow_mul R.nn.le]
    congr 1
    push_cast
    ring
  have hdf : R.q.df = df bg err := by rw [hq]; rfl
  have hθ := R.penetration hs hd.1
  have hsqrtθ : Real.sqrt (R.G.θ e) ≤ R.N ^ (df bg err / 2) := by
    have hθnn : 0 ≤ R.G.θ e := (R.G.θ_pos e).le
    have := Real.sqrt_le_sqrt (hθ.trans_eq (by rw [hdf]))
    refine this.trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul R.nn.le]
    ring_nf
  have hpointC :
      4 * (R.arc hs hd.1).C * Real.sqrt 41 * R.C ^ 3 * Real.sqrt (R.G.θ e) ≤
        R.N ^ d2 bg := by
    have hArcnn : 0 ≤ (R.arc hs hd.1).C := by linarith [(R.arc hs hd.1).C_large]
    have hCnn : 0 ≤ R.C ^ 3 := pow_nonneg (by linarith [R.large]) _
    have hcoeff : 0 ≤ 4 * (R.arc hs hd.1).C * Real.sqrt 41 * R.C ^ 3 := by
      positivity
    have h1 := mul_le_mul_of_nonneg_left hsqrtθ hcoeff
    have h2 : 4 * (R.arc hs hd.1).C * Real.sqrt 41 * R.C ^ 3 *
        R.N ^ (df bg err / 2) =
        4 * arcConst bg * Real.sqrt 41 *
          R.N ^ (3 * kappa bg err * (Settings.power bg.p : ℝ) + df bg err / 2) := by
      rw [hArc, hCpow, mul_assoc, ← Real.rpow_add R.nn]
    have hnum' := hnum.2.2.2
    rw [hN] at h1 h2 ⊢
    exact h1.trans (h2.le.trans hnum')
  refine ⟨R.traverse_time hs hd htr,
    R.traverse_not_point (bg := bg) hs hd htr hpointC, ?_, ?_, ?_⟩
  · exact R.traverse_centre hs hd htr (by simpa [hN] using hnum.1)
  · have hb241 : (241 : ℝ) ≤ A.b ^ centrePow bg := by
      rw [hb, hN]
      exact hnum.2.1
    exact R.traverse_centre hs hd htr hb241
  · intro hwlight
    have hZ : boostC A * R.Z * R.N ^ (7 / 10 : ℝ) <
        R.N * (R.N ^ (-R.q.c)) ^ 2 := by
      have := hdeep hnA hm R hq e
      rwa [R.path_Z e] at this
    have hQ : R.G.Q e < R.N ^ (-R.q.c) := by
      by_contra hle
      have := R.deep_weight_large hs hd (le_of_not_gt hle) hZ
      linarith
    have hΛ : 1 < (R.G.extra e).Λ := by
      rw [R.slow_boost hs hd hQ]
      have : 0 < R.N ^ R.q.D := Real.rpow_pos_of_pos R.nn _
      linarith
    have hv := R.active_velocity hs ht hΛ
      (R.traverse_subset hs hd htr).2
    have hsmall : R.N ^ (-R.q.c / 2) ≤ R.Csp := by
      have hc : R.q.c = cf bg err := by rw [hq]; rfl
      have : R.N ^ (-cf bg err / 2) ≤ 2 := by simpa [hN, hc] using hnum.2.2.1
      have hc' : -R.q.c / 2 = -cf bg err / 2 := by rw [hc]
      rw [hc']
      exact this.trans R.Csp_ge_two
    intro hbad
    have : R.Csp < ‖R.P.v e.l e.r (max t 0)‖ := hbad
    have ht0 : t ≤ R.P.s := (R.traverse_subset hs hd htr).2
    exact (not_lt_of_ge (hv.trans hsmall)) this

end
end NewtonI.Physical




