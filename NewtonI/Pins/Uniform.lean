import NewtonI.Pins.Final
import NewtonI.Secant.Rough
import NewtonI.Occupation.Cut
import NewtonI.Parameters.Simultaneous
import NewtonI.Sync.Window

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

open Trial Cover Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical

lemma block_exp_le (p : ℕ) : 247 + 4 * p ≤ 13 * Settings.power p := by
  unfold Settings.power
  omega

lemma spike_exp_le (p : ℕ) : 309 + 2 * p ≤ 13 * Settings.power p := by
  unfold Settings.power
  omega

lemma pow_budget_numeric {N κ d : ℝ} {e : ℕ} (hN : 1 ≤ N)
    (_hκ : 0 ≤ κ) (he : (e : ℝ) * κ ≤ d) :
    (N ^ κ) ^ e ≤ N ^ d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hN)]
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- Pure numerical spike coefficient. No family and no trial are fixed
before the threshold. -/
lemma spike_coeff_numeric (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n : ℝ)
      let b := N ^ kappa bg err
      let p := bg.p
      4 * b ^ (247 + 4 * p) * N⁻¹ +
        4 * b ^ (309 + 2 * p) * (1 + Real.log N) ^ 2 *
          Real.sqrt (Real.log N) * N ^ (-(1 : ℝ) / 6) *
          N ^ (lamStar bg / 2) ≤ N ^ (-2 * d2 bg) := by
  have hd := d2_pos bg
  have hlam : lamStar bg < 1 / 100000 := by
    have := lamStar_small bg
    norm_num at this ⊢
    linarith
  have hdsmall := d2_lt bg
  have hκ := kappa_pos bg herr
  have hbud := kappa_pin_budget bg herr
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (log_absorb (by positivity : 0 < d2 bg / 4)),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hd).eventually_ge_atTop 8),
    eventually_ge_atTop 3] with n hlog h8 hn
  let N := (n : ℝ)
  let b := N ^ kappa bg err
  let p := bg.p
  have hNpos : 0 < N := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hN1 : 1 ≤ N := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hbp : b ^ (247 + 4 * p) ≤ N ^ (d2 bg / 4) := by
    refine pow_budget_numeric hN1 hκ.le ?_
    have hle : ((247 + 4 * p : ℕ) : ℝ) ≤ 13 * (Settings.power p : ℝ) := by
      exact_mod_cast block_exp_le p
    have := mul_le_mul_of_nonneg_right hle hκ.le
    linarith
  have hsp : b ^ (309 + 2 * p) ≤ N ^ (d2 bg / 4) := by
    refine pow_budget_numeric hN1 hκ.le ?_
    have hle : ((309 + 2 * p : ℕ) : ℝ) ≤ 13 * (Settings.power p : ℝ) := by
      exact_mod_cast spike_exp_le p
    have := mul_le_mul_of_nonneg_right hle hκ.le
    linarith
  have hblock : 4 * b ^ (247 + 4 * p) * N⁻¹ ≤ 4 * N ^ (-3 * d2 bg) := by
    have h1 : b ^ (247 + 4 * p) * N⁻¹ ≤ N ^ (d2 bg / 4) * N⁻¹ :=
      mul_le_mul_of_nonneg_right hbp (inv_nonneg.2 hNpos.le)
    have h2 : N ^ (d2 bg / 4) * N⁻¹ = N ^ (-1 + d2 bg / 4) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos]
      ring_nf
    have h3 : -1 + d2 bg / 4 ≤ -3 * d2 bg := by linarith
    have h4 : N ^ (-1 + d2 bg / 4) ≤ N ^ (-3 * d2 bg) :=
      Real.rpow_le_rpow_of_exponent_le hN1 h3
    have := (h1.trans_eq h2).trans h4
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 4)
  have hmain :
      4 * b ^ (309 + 2 * p) * (1 + Real.log N) ^ 2 *
          Real.sqrt (Real.log N) * N ^ (-(1 : ℝ) / 6) *
          N ^ (lamStar bg / 2) ≤ 4 * N ^ (-3 * d2 bg) := by
    have hlognn : 0 ≤ (1 + Real.log N) ^ 2 * Real.sqrt (Real.log N) :=
      mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    have hpow : b ^ (309 + 2 * p) *
        ((1 + Real.log N) ^ 2 * Real.sqrt (Real.log N)) ≤ N ^ (d2 bg / 2) := by
      have := mul_le_mul hsp hlog hlognn (Real.rpow_nonneg hNpos.le _)
      refine this.trans_eq ?_
      rw [← Real.rpow_add hNpos]
      ring_nf
    have hrest : N ^ (-(1 : ℝ) / 6) * N ^ (lamStar bg / 2) * N ^ (d2 bg / 2) ≤
        N ^ (-3 * d2 bg) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hnn : 0 ≤ N ^ (-(1 : ℝ) / 6) * N ^ (lamStar bg / 2) :=
      mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _)
    have hbound := mul_le_mul_of_nonneg_left hpow hnn
    have hbound' :
        (N ^ (-(1 : ℝ) / 6) * N ^ (lamStar bg / 2)) *
          (b ^ (309 + 2 * p) *
            ((1 + Real.log N) ^ 2 * Real.sqrt (Real.log N))) ≤
          N ^ (-3 * d2 bg) := by
      refine hbound.trans ?_
      convert hrest using 1
    have hreassoc :
        4 * b ^ (309 + 2 * p) * (1 + Real.log N) ^ 2 *
            Real.sqrt (Real.log N) * N ^ (-(1 : ℝ) / 6) *
            N ^ (lamStar bg / 2) =
          4 * ((N ^ (-(1 : ℝ) / 6) * N ^ (lamStar bg / 2)) *
            (b ^ (309 + 2 * p) *
              ((1 + Real.log N) ^ 2 * Real.sqrt (Real.log N)))) := by
      ring
    rw [hreassoc]
    exact mul_le_mul_of_nonneg_left hbound' (by norm_num)
  have hsum8 : 8 * N ^ (-3 * d2 bg) ≤ N ^ (-2 * d2 bg) := by
    have := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hNpos.le (-3 * d2 bg))
    refine this.trans_eq ?_
    rw [← Real.rpow_add hNpos]
    ring_nf
  have := add_le_add hblock hmain
  refine this.trans ?_
  have : 4 * N ^ (-3 * d2 bg) + 4 * N ^ (-3 * d2 bg) = 8 * N ^ (-3 * d2 bg) := by
    ring
  rw [this]
  exact hsum8

lemma boostC_matches {bg : Background} {A : Cover.Family} {n : ℕ}
    (hm : Matches bg A n) : boostC A = bg.boost := by
  simp [boostC, incidenceC, Background.boost, hm.2.2.1, hm.2.2.2.1]

lemma deep_gap (bg : Background) {err : ℝ} (herr : 0 < err) :
    eps bg err / 2 - 2 * cf bg err < 3 / 10 - 2 * cf bg err := by
  have he := eps_pos bg herr
  have := eps_small bg herr
  linarith

/-- The deep-weight threshold used by `deep_weight_large` holds for large `N`. -/
lemma deep_weight_eventual (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr →
      ∀ e : Edge A.n,
        boostC A * (R.G.path e).Z * R.N ^ (7 / 10 : ℝ) <
          R.N * (R.N ^ (-R.q.c)) ^ 2 := by
  have hgap := deep_gap bg herr
  have ha : 0 < eps bg err / 2 - 2 * cf bg err := by
    have := cf_pos bg herr
    have he := eps_pos bg herr
    unfold cf
    linarith
  have hb : 0 < 3 / 10 - 2 * cf bg err := ha.trans hgap
  filter_upwards [eventually_boost bg.boost (eps bg err / 2 - 2 * cf bg err)
      bg.boost_pos ha,
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (sub_pos.2 hgap)).eventually_gt_atTop 1),
    eventually_ge_atTop 3] with n hboost hsep hn
  intro A hnA hm R hq e
  subst hnA
  have hN1 : 1 ≤ R.N := R.one
  have hNpos : 0 < R.N := R.nn
  have hNeq : R.N = (A.n : ℝ) := rfl
  have hZ : (R.G.path e).Z ≤ Real.log R.N := by
    have := R.zLog e
    simpa [Trial.logN, probeLog, hNeq] using this
  have hboost' : bg.boost * Real.log R.N ≤ R.N ^ (eps bg err / 2 - 2 * cf bg err) := by
    simpa [hNeq] using hboost
  have hsep' : (1 : ℝ) < R.N ^ ((3 / 10 - 2 * cf bg err) -
      (eps bg err / 2 - 2 * cf bg err)) := by
    simpa [hNeq] using hsep
  have hpow : R.N ^ (eps bg err / 2 - 2 * cf bg err) <
      R.N ^ (3 / 10 - 2 * cf bg err) := by
    have := mul_lt_mul_of_pos_left hsep'
      (Real.rpow_pos_of_pos hNpos (eps bg err / 2 - 2 * cf bg err))
    rw [mul_one, ← Real.rpow_add hNpos] at this
    convert this using 2
    ring
  have hleft : boostC A * (R.G.path e).Z ≤
      R.N ^ (eps bg err / 2 - 2 * cf bg err) := by
    rw [boostC_matches hm]
    have hlog : 0 ≤ Real.log R.N := Real.log_nonneg hN1
    have := mul_le_mul_of_nonneg_left hZ bg.boost_pos.le
    exact this.trans hboost'
  have hstrict : boostC A * (R.G.path e).Z <
      R.N ^ (3 / 10 - 2 * cf bg err) :=
    hleft.trans_lt hpow
  have hc : R.q.c = cf bg err := by
    rw [hq]
    rfl
  have hmul := mul_lt_mul_of_pos_right hstrict
    (Real.rpow_pos_of_pos hNpos (7 / 10))
  have hcancel : R.N ^ (3 / 10 - 2 * cf bg err) * R.N ^ (7 / 10 : ℝ) =
      R.N * (R.N ^ (-R.q.c)) ^ 2 := by
    rw [hc, ← Real.rpow_add hNpos]
    have hexp : 3 / 10 - 2 * cf bg err + 7 / 10 = 1 - 2 * cf bg err := by ring
    rw [hexp]
    have h1 : R.N ^ (1 - 2 * cf bg err) = R.N * R.N ^ (-2 * cf bg err) := by
      rw [show (1 : ℝ) - 2 * cf bg err = 1 + (-2 * cf bg err) by ring,
        Real.rpow_add hNpos, Real.rpow_one]
    have h2 : (R.N ^ (-cf bg err)) ^ 2 = R.N ^ (-2 * cf bg err) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      ring_nf
    rw [h1, h2]
  rw [hcancel] at hmul
  exact hmul

lemma spike_coeff_numeric_at (bg : Background) {err : ℝ} (_herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      (1 + Real.log (n : ℝ)) ^ 2 * Real.sqrt (Real.log (n : ℝ)) ≤
        (n : ℝ) ^ (d2 bg / 4) ∧ (8 : ℝ) ≤ (n : ℝ) ^ d2 bg ∧ 3 ≤ n := by
  have hd := d2_pos bg
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (log_absorb (by positivity : 0 < d2 bg / 4)),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hd).eventually_ge_atTop 8),
    eventually_ge_atTop 3] with n hlog h8 hn
  exact ⟨hlog, h8, hn⟩

lemma speed_exception_uniform (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr →
        R.Stopped → R.traceSize →
        ∀ e : Edge A.n, R.G.w e ≤ R.N ^ (7 / 10 : ℝ) →
          (R.G.μ e).real (R.speedBad e) ≤ R.N ^ (-2 * d2 bg) * R.G.w e := by
  have hFits := settings_fits bg herr (C1choice_pos bg)
  filter_upwards [spike_coeff_numeric_at bg herr, deep_weight_eventual bg herr,
    Occupation.light_eventual (qChoice bg err herr) hFits] with n hnum hdeep hlight
  intro A hnA hm R hq hs ht e hw
  have hb : A.b = R.N ^ kappa bg err := by
    rw [R.scale, hq]
    rfl
  have hlam : R.L.lamStar = lamStar bg := by
    change R.q.test.lamStar = lamStar bg
    rw [hq]
    rfl
  have hN : R.N = (n : ℝ) := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  have hlog : (1 + Real.log R.N) ^ 2 * Real.sqrt (Real.log R.N) ≤
      R.N ^ (d2 bg / 4) := by
    simpa [hN] using hnum.1
  have h8 : (8 : ℝ) ≤ R.N ^ d2 bg := by simpa [hN] using hnum.2.1
  have hl : R.light := by
    change Occupation.Light R.q A.n
    simpa [hq, hnA] using hlight
  exact Trial.speed_exception_at R hs ht hl herr hm.2.1 hm.2.2.1 hb hlam n hnA
    hnum.2.2 hlog h8 e hw (hdeep hnA hm R hq e)

/-- `(p Q)^2` is controlled by the weight lower bound and `weight_cap`. -/
lemma pQ_sq_numeric {N C p Q w : ℝ}
    (hN : 0 < N) (hp : 0 < p) (hQ : 0 < Q) (hw : N ^ (-(1 : ℝ) / 10) ≤ w)
    (hcap : w ≤ 41 * C ^ 6 * (N⁻¹ / (p ^ 2 * Q ^ 2))) :
    (p * Q) ^ 2 ≤ 41 * C ^ 6 * N ^ (-(9 : ℝ) / 10) := by
  have hpQ : 0 < p * Q := mul_pos hp hQ
  have hsq : 0 < (p * Q) ^ 2 := sq_pos_of_pos hpQ
  have hmul : w * (p * Q) ^ 2 ≤ 41 * C ^ 6 * N⁻¹ := by
    have := mul_le_mul_of_nonneg_right hcap hsq.le
    refine this.trans_eq ?_
    field_simp [hp.ne', hQ.ne']
  have hlow : N ^ (-(1 : ℝ) / 10) * (p * Q) ^ 2 ≤ w * (p * Q) ^ 2 :=
    mul_le_mul_of_nonneg_right hw hsq.le
  have hle : N ^ (-(1 : ℝ) / 10) * (p * Q) ^ 2 ≤ 41 * C ^ 6 * N⁻¹ :=
    hlow.trans hmul
  have hdiv : (p * Q) ^ 2 ≤ (41 * C ^ 6 * N⁻¹) / N ^ (-(1 : ℝ) / 10) :=
    (le_div_iff₀' (Real.rpow_pos_of_pos hN _)).2 hle
  refine hdiv.trans_eq ?_
  have hinv : (N ^ (-(1 : ℝ) / 10))⁻¹ = N ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_neg hN.le]
    ring_nf
  have hprod : N⁻¹ * N ^ ((1 : ℝ) / 10) = N ^ (-(9 : ℝ) / 10) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hN]
    ring_nf
  rw [div_eq_mul_inv, hinv, mul_assoc, hprod]

lemma pQ_numeric {N C p Q w : ℝ}
    (hN : 0 < N) (hC : 0 ≤ C) (hp : 0 < p) (hQ : 0 < Q)
    (hw : N ^ (-(1 : ℝ) / 10) ≤ w)
    (hcap : w ≤ 41 * C ^ 6 * (N⁻¹ / (p ^ 2 * Q ^ 2))) :
    p * Q ≤ Real.sqrt 41 * C ^ 3 * N ^ (-(9 : ℝ) / 20) := by
  have hsq := pQ_sq_numeric hN hp hQ hw hcap
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hpQ : 0 ≤ p * Q := (mul_pos hp hQ).le
  rw [Real.sqrt_sq hpQ] at hsqrt
  refine hsqrt.trans_eq ?_
  have h41 : 0 ≤ (41 : ℝ) := by norm_num
  rw [Real.sqrt_mul (mul_nonneg h41 (pow_nonneg hC _))]
  have hC6 : Real.sqrt (C ^ 6) = C ^ 3 := by
    rw [show C ^ 6 = (C ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hC _)]
  have hNsq : Real.sqrt (N ^ (-(9 : ℝ) / 10)) = N ^ (-(9 : ℝ) / 20) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
    ring_nf
  have hC6n : 0 ≤ C ^ 6 := pow_nonneg hC _
  rw [Real.sqrt_mul h41, hC6, hNsq]

lemma pQ_of_weight {A : Cover.Family} (R : Trial A) (s : R.Stopped) (e : Edge A.n)
    (hi : R.G.isolated R.L e)
    (hw : R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e) :
    R.G.p e * R.G.Q e ≤
      Real.sqrt 41 * R.C ^ 3 * R.N ^ (-(9 : ℝ) / 20) := by
  let U := R.uniform s hi
  have hp : 0 < R.G.p e := U.toGeometry.pp
  have hN : (R.G.path e).N = R.N := rfl
  have hcap : R.G.w e ≤
      41 * R.C ^ 6 * (R.N⁻¹ / (R.G.p e ^ 2 * R.G.Q e ^ 2)) := by
    simpa [Pulse.amp, Pulse.m, Pulse.N, hN] using U.weight_cap
  exact pQ_numeric R.nn U.pos.le hp (R.G.QQ e) hw hcap

/-- Ordinary centre exceptions, as a set of times. -/
def centreBad {A : Cover.Family} (R : Trial A) (e : Edge A.n) (d₂ : ℝ) : Set ℝ :=
  {t | R.N ^ d₂ * (R.G.path e).width (R.G.τ e) < |t - R.G.τ e|}

lemma centre_exception_at {A : Cover.Family} (R : Trial A) (s : R.Stopped)
    (e : Edge A.n) (hi : R.G.isolated R.L e)
    {bg : Background} {err : ℝ} (herr : 0 < err)
    (hT : A.T = bg.T) (hH : A.H = bg.H)
    (hq : R.q = qChoice bg err herr)
    (hw : R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e)
    (hM : 1 ≤ R.N ^ d2 bg)
    (h288 : (288 : ℝ) ≤ R.N ^ (d2 bg / 8))
    (h2 : (2 : ℝ) ≤ R.N ^ (d2 bg / 8))
    (hconst : 288 * Real.sqrt 41 ≤ R.N ^ ((1 : ℝ) / 5)) :
    (R.G.μ e).real (centreBad R e (d2 bg)) ≤
      R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e := by
  let U := R.uniform s hi
  have htail := Trial.centre_tail R s e U hM
  have hpQ := pQ_of_weight R s e hi hw
  have hp : profilePower A = bg.p := profile_eq_bg (A := A) hT hH
  have hb : A.b = R.N ^ kappa bg err := by
    rw [R.scale, hq]
    rfl
  have hC : R.C = A.b ^ Settings.power bg.p := by
    change R.q.C (profilePower A) A.n = _
    rw [Settings.C, hp, R.scale]
  have hκ := kappa_pos bg herr
  have hbud := kappa_pin_budget bg herr
  have hpowC (k : ℕ) :
      R.C ^ k = R.N ^ (kappa bg err * ((Settings.power bg.p * k : ℕ) : ℝ)) := by
    rw [hC, hb, ← pow_mul, ← Real.rpow_natCast (R.N ^ kappa bg err),
      ← Real.rpow_mul R.nn.le]
  have hC13 : R.C ^ 13 ≤ R.N ^ (d2 bg / 4) := by
    rw [hpowC 13]
    refine Real.rpow_le_rpow_of_exponent_le R.one ?_
    have : kappa bg err * (13 * (Settings.power bg.p : ℝ)) ≤ d2 bg / 4 := by
      rw [mul_comm]
      exact hbud.le
    convert this using 1
    norm_cast
    ring
  have hC16 : R.C ^ 16 ≤ R.N ^ ((4 : ℝ) / 13 * d2 bg) := by
    rw [hpowC 16]
    refine Real.rpow_le_rpow_of_exponent_le R.one ?_
    have h16 : (16 : ℝ) * (Settings.power bg.p : ℝ) * kappa bg err <
        (4 : ℝ) / 13 * d2 bg := by
      have := mul_lt_mul_of_pos_left hbud (by norm_num : (0 : ℝ) < 16 / 13)
      have heq : (16 : ℝ) / 13 * (13 * (Settings.power bg.p : ℝ) * kappa bg err) =
          16 * (Settings.power bg.p : ℝ) * kappa bg err := by ring
      have heq' : (16 : ℝ) / 13 * (d2 bg / 4) = (4 : ℝ) / 13 * d2 bg := by ring
      rw [← heq, ← heq']
      exact this
    have : kappa bg err * (16 * (Settings.power bg.p : ℝ)) ≤ (4 : ℝ) / 13 * d2 bg := by
      rw [mul_comm]
      exact h16.le
    convert this using 1
    norm_cast
    ring
  have hN := R.nn
  have hMsq : ((R.N ^ d2 bg) ^ 2)⁻¹ = R.N ^ (-2 * d2 bg) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_neg hN.le]
    ring_nf
  have hfirst :
      288 * R.C ^ 13 * R.N ^ (-2 * d2 bg) ≤ R.N ^ (-(13 : ℝ) / 8 * d2 bg) := by
    have hprod : 288 * R.C ^ 13 ≤ R.N ^ (d2 bg / 8 + d2 bg / 4) := by
      have := mul_le_mul h288 hC13 (pow_nonneg R.pos_C.le _)
        (Real.rpow_nonneg hN.le _)
      refine this.trans_eq ?_
      rw [← Real.rpow_add hN]
    have := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hN.le (-2 * d2 bg))
    refine this.trans_eq ?_
    rw [← Real.rpow_add hN]
    ring_nf
  have hsecond :
      288 * Real.sqrt 41 * R.C ^ 16 * R.N ^ (-(9 : ℝ) / 20) ≤
        R.N ^ (-(13 : ℝ) / 8 * d2 bg) := by
    have hgap : (4 : ℝ) / 13 * d2 bg + 1 / 5 - 9 / 20 ≤ -(13 : ℝ) / 8 * d2 bg := by
      have hd := d2_lt bg
      nlinarith
    have hprod : 288 * Real.sqrt 41 * R.C ^ 16 ≤
        R.N ^ ((1 : ℝ) / 5 + (4 : ℝ) / 13 * d2 bg) := by
      have := mul_le_mul hconst hC16 (pow_nonneg R.pos_C.le _)
        (Real.rpow_nonneg hN.le _)
      refine this.trans_eq ?_
      rw [← Real.rpow_add hN]
    have := mul_le_mul_of_nonneg_right hprod
      (Real.rpow_nonneg hN.le (-(9 : ℝ) / 20))
    refine this.trans ?_
    rw [← Real.rpow_add hN]
    exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith)
  have hsum :
      288 * R.C ^ 13 * (R.N ^ (-2 * d2 bg) + R.G.p e * R.G.Q e) ≤
        2 * R.N ^ (-(13 : ℝ) / 8 * d2 bg) := by
    have hpQ' : R.G.p e * R.G.Q e ≤
        Real.sqrt 41 * R.C ^ 3 * R.N ^ (-(9 : ℝ) / 20) := hpQ
    have hsplit :
        288 * R.C ^ 13 * (R.N ^ (-2 * d2 bg) + R.G.p e * R.G.Q e) ≤
          288 * R.C ^ 13 * R.N ^ (-2 * d2 bg) +
            288 * Real.sqrt 41 * R.C ^ 16 * R.N ^ (-(9 : ℝ) / 20) := by
      have hC13nn : 0 ≤ 288 * R.C ^ 13 := by
        have := R.pos_C
        positivity
      have := mul_le_mul_of_nonneg_left hpQ' hC13nn
      have hpow : R.C ^ 13 * R.C ^ 3 = R.C ^ 16 := by ring
      nlinarith
    have := add_le_add hfirst hsecond
    have htwo : R.N ^ (-(13 : ℝ) / 8 * d2 bg) + R.N ^ (-(13 : ℝ) / 8 * d2 bg) =
        2 * R.N ^ (-(13 : ℝ) / 8 * d2 bg) := by ring
    exact hsplit.trans (this.trans_eq htwo)
  have hfinal : 2 * R.N ^ (-(13 : ℝ) / 8 * d2 bg) ≤
      R.N ^ (-(3 : ℝ) / 2 * d2 bg) := by
    have := mul_le_mul_of_nonneg_right h2
      (Real.rpow_nonneg hN.le (-(13 : ℝ) / 8 * d2 bg))
    refine this.trans_eq ?_
    rw [← Real.rpow_add hN]
    ring_nf
  have hmass := htail
  rw [hMsq] at hmass
  have hw0 : 0 ≤ R.G.w e := (R.G.extra e).w_pos.le
  have := mul_le_mul_of_nonneg_right (hsum.trans hfinal) hw0
  refine hmass.trans ?_
  convert this using 1

lemma centre_numeric (bg : Background) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ (n : ℝ) ^ d2 bg ∧
      (288 : ℝ) ≤ (n : ℝ) ^ (d2 bg / 8) ∧
      (2 : ℝ) ≤ (n : ℝ) ^ (d2 bg / 8) ∧
      288 * Real.sqrt 41 ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
  have hd := d2_pos bg
  have hd8 : 0 < d2 bg / 8 := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hd).eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hd8).eventually_ge_atTop 288),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_ge_atTop
        (288 * Real.sqrt 41))] with n h1 h288 hconst
  refine ⟨h1, h288, ?_, hconst⟩
  have : (2 : ℝ) ≤ 288 := by norm_num
  exact this.trans h288

lemma centre_exception_uniform (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr →
        R.Stopped →
        ∀ e : Edge A.n, R.G.isolated R.L e →
          R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
          (R.G.μ e).real (centreBad R e (d2 bg)) ≤
            R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e := by
  filter_upwards [centre_numeric bg] with n hnum
  intro A hnA hm R hq hs e hi hw
  have hN : R.N = (n : ℝ) := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  exact centre_exception_at R hs e hi herr hm.2.1 hm.2.2.1 hq hw
    (by simpa [hN] using hnum.1)
    (by simpa [hN] using hnum.2.1)
    (by simpa [hN] using hnum.2.2.1)
    (by simpa [hN] using hnum.2.2.2)

lemma pointBad_uniform (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr →
        R.Stopped → R.traceSize →
        ∀ e : Edge A.n,
          (R.G.μ e).real (R.pointBad e (d2 bg)) ≤
            R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e := by
  have hd8 : 0 < d2 bg / 4 := by
    have := d2_pos bg
    positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hd8).eventually_ge_atTop 288)] with n h288
  intro A hnA hm R hq hs ht e
  have hN : R.N = (n : ℝ) := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  have hratio := Trial.pointBad_reserved R hs ht.1 e herr hm.2.1 hm.2.2.1 hq
    (by simpa [hN] using h288)
  have hw0 : 0 < R.G.w e := (R.G.extra e).w_pos
  have := (div_le_iff₀ hw0).1 hratio
  exact this

lemma speed_exception_reserved (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr →
        R.Stopped → R.traceSize →
        ∀ e : Edge A.n, R.G.w e ≤ R.N ^ (7 / 10 : ℝ) →
          (R.G.μ e).real (R.speedBad e) ≤
            R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e := by
  filter_upwards [speed_exception_uniform bg herr, eventually_ge_atTop 1] with n hspeed hn
  intro A hnA hm R hq hs ht e hw
  have hmass := hspeed hnA hm R hq hs ht e hw
  have hN : 1 ≤ R.N := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hNeq : R.N = (n : ℝ) := by
      change (A.n : ℝ) = n
      exact_mod_cast hnA
    simpa [hNeq] using this
  have hexp : R.N ^ (-2 * d2 bg) ≤ R.N ^ (-(3 : ℝ) / 2 * d2 bg) :=
    Real.rpow_le_rpow_of_exponent_le hN (by
      have := d2_pos bg
      linarith)
  have hw0 : 0 ≤ R.G.w e := (R.G.extra e).w_pos.le
  exact hmass.trans (mul_le_mul_of_nonneg_right hexp hw0)

/-- Speed, point-scale and ordinary centre exceptions, together with the
finite union, all after the particle number is large. Recent-time
exceptions are not included. -/
lemma pins_exception_uniform (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr →
        R.Stopped → R.traceSize →
        (∀ e : Edge A.n, R.G.w e ≤ R.N ^ (7 / 10 : ℝ) →
          (R.G.μ e).real (R.speedBad e) ≤
            R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e) ∧
        (∀ e : Edge A.n,
          (R.G.μ e).real (R.pointBad e (d2 bg)) ≤
            R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e) ∧
        (∀ e : Edge A.n, R.G.isolated R.L e →
          R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
          (R.G.μ e).real (centreBad R e (d2 bg)) ≤
            R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e) ∧
        (∀ e : Edge A.n, R.G.isolated R.L e →
          R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
          R.G.w e ≤ R.N ^ (7 / 10 : ℝ) →
          (R.G.μ e).real
              (R.speedBad e ∪ R.pointBad e (d2 bg) ∪ centreBad R e (d2 bg)) ≤
            R.N ^ (-d2 bg) * R.G.w e) := by
  have hd2 : 0 < d2 bg / 2 := by
    have := d2_pos bg
    positivity
  filter_upwards [speed_exception_reserved bg herr, pointBad_uniform bg herr,
    centre_exception_uniform bg herr, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hd2).eventually_ge_atTop 3)] with n hs hp hc hn hcardN
  intro A hnA hm R hq hstop ht
  refine ⟨hs hnA hm R hq hstop ht, hp hnA hm R hq hstop ht, hc hnA hm R hq hstop, ?_⟩
  intro e hi hwlo hwhi
  have hN : 1 ≤ R.N := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hNeq : R.N = (n : ℝ) := by
      change (A.n : ℝ) = n
      exact_mod_cast hnA
    simpa [hNeq] using this
  have hcard : (3 : ℝ) ≤ R.N ^ (d2 bg / 2) := by
    have hNeq : R.N = (n : ℝ) := by
      change (A.n : ℝ) = n
      exact_mod_cast hnA
    simpa [hNeq] using hcardN
  let E : Fin 3 → Set ℝ := fun i =>
    if i = 0 then R.speedBad e
    else if i = 1 then R.pointBad e (d2 bg)
    else centreBad R e (d2 bg)
  have hE : ∀ i, (R.G.μ e).real (E i) ≤
      R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e := by
    intro i
    fin_cases i
    · simpa [E] using hs hnA hm R hq hstop ht e hwhi
    · simpa [E] using hp hnA hm R hq hstop ht e
    · simpa [E] using hc hnA hm R hq hstop e hi hwlo
  have : IsFiniteMeasure (R.G.μ e) := (R.G.extra e).ω.finite
  have hunion := Trial.finite_bad_union (R.G.μ e) E
    (R.G.extra e).w_pos.le hN (d2_pos bg) (by simpa using hcard) hE
  have hset : (⋃ i, E i) =
      R.speedBad e ∪ R.pointBad e (d2 bg) ∪ centreBad R e (d2 bg) := by
    ext t
    constructor
    · intro ht'
      rcases Set.mem_iUnion.1 ht' with ⟨i, hi'⟩
      fin_cases i <;> simp [E] at hi' ⊢ <;> tauto
    · intro ht'
      rcases ht' with (h | h) | h
      · exact Set.mem_iUnion.2 ⟨0, by simp [E, h]⟩
      · exact Set.mem_iUnion.2 ⟨1, by simp [E, h]⟩
      · exact Set.mem_iUnion.2 ⟨2, by simp [E, h]⟩
  simpa [hset] using hunion

/-- Exponent in the strong centre window `|t - τ| ≤ b^{C₁₁} h`. -/
def centrePow (bg : Background) : ℕ := 13 * Settings.power bg.p + 10

def strongCentreBad {A : Cover.Family} (R : Trial A) (e : Edge A.n)
    (bg : Background) : Set ℝ :=
  {t | A.b ^ centrePow bg * (R.G.path e).width (R.G.τ e) < |t - R.G.τ e|}

lemma strong_centre_coeff {C M pQ u : ℝ}
    (hC : 0 ≤ C)
    (hfirst : 288 * C ^ 13 * (M ^ 2)⁻¹ ≤ (1 : ℝ) / 200)
    (hpQ : pQ ≤ Real.sqrt 41 * C ^ 3 * u)
    (hsecond : 288 * Real.sqrt 41 * C ^ 16 * u ≤ (1 : ℝ) / 200) :
    288 * C ^ 13 * ((M ^ 2)⁻¹ + pQ) ≤ (1 : ℝ) / 100 := by
  have hmul : 288 * C ^ 13 * pQ ≤
      288 * C ^ 13 * (Real.sqrt 41 * C ^ 3 * u) :=
    mul_le_mul_of_nonneg_left hpQ (mul_nonneg (by norm_num) (pow_nonneg hC _))
  have hre : 288 * C ^ 13 * (Real.sqrt 41 * C ^ 3 * u) =
      288 * Real.sqrt 41 * C ^ 16 * u := by ring
  have htail : 288 * C ^ 13 * pQ ≤ (1 : ℝ) / 200 :=
    hmul.trans (hre.le.trans hsecond)
  have hsplit : 288 * C ^ 13 * ((M ^ 2)⁻¹ + pQ) =
      288 * C ^ 13 * (M ^ 2)⁻¹ + 288 * C ^ 13 * pQ := by ring
  rw [hsplit]
  linarith

lemma strong_centre_at {A : Cover.Family} (R : Trial A) (s : R.Stopped)
    (e : Edge A.n) (hi : R.G.isolated R.L e)
    {bg : Background} {err : ℝ} (_herr : 0 < err)
    (_hw : R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e)
    (hb2 : (2 : ℝ) ≤ A.b)
    (hsmall : 288 * R.C ^ 13 * ((A.b ^ centrePow bg) ^ 2)⁻¹ ≤ (1 : ℝ) / 200)
    (hpQsmall : R.G.p e * R.G.Q e ≤
      Real.sqrt 41 * R.C ^ 3 * R.N ^ (-(9 : ℝ) / 20))
    (hsecond : 288 * Real.sqrt 41 * R.C ^ 16 * R.N ^ (-(9 : ℝ) / 20) ≤
      (1 : ℝ) / 200) :
    (R.G.μ e).real (strongCentreBad R e bg) ≤ (1 : ℝ) / 100 * R.G.w e := by
  let U := R.uniform s hi
  have hbpos : 0 < A.b := lt_of_lt_of_le (by norm_num) hb2
  have hM : 1 ≤ A.b ^ centrePow bg := one_le_pow₀ (le_trans (by norm_num) hb2)
  have hMpos : 0 < A.b ^ centrePow bg := pow_pos hbpos _
  have htail := Trial.centre_tail R s e U hM
  have hcoeff := strong_centre_coeff (M := A.b ^ centrePow bg) R.pos_C.le
    hsmall hpQsmall hsecond
  have hw0 : 0 ≤ R.G.w e := (R.G.extra e).w_pos.le
  have hmul := mul_le_mul_of_nonneg_right hcoeff hw0
  refine htail.trans ?_
  simpa [strongCentreBad] using hmul


lemma strong_centre_numeric (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      let b := (n : ℝ) ^ kappa bg err
      (2 : ℝ) ≤ b ∧
      288 * b ^ (13 * Settings.power bg.p) * ((b ^ centrePow bg) ^ 2)⁻¹ ≤
        (1 : ℝ) / 200 ∧
      288 * Real.sqrt 41 * (b ^ Settings.power bg.p) ^ 16 *
          (n : ℝ) ^ (-(9 : ℝ) / 20) ≤ (1 : ℝ) / 200 := by
  have hκ := kappa_pos bg herr
  have hbud := kappa_pin_budget bg herr
  have hd := d2_lt bg
  have hexp : 16 * (Settings.power bg.p : ℝ) * kappa bg err < 9 / 20 := by
    have hp : (0 : ℝ) ≤ Settings.power bg.p := Nat.cast_nonneg _
    have : 13 * (Settings.power bg.p : ℝ) * kappa bg err < 1 / 4000 := by
      have := hbud
      nlinarith
    nlinarith
  have hgap : 0 < (9 : ℝ) / 20 -
      16 * (Settings.power bg.p : ℝ) * kappa bg err := sub_pos.2 hexp
  have htend :
      Tendsto (fun n : ℕ =>
        288 * Real.sqrt 41 * (n : ℝ) ^
          (-((9 : ℝ) / 20 - 16 * (Settings.power bg.p : ℝ) * kappa bg err)))
        atTop (𝓝 0) :=
    (by
      have h0 := (tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop
      simpa using h0.const_mul (288 * Real.sqrt 41))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hκ).eventually_ge_atTop (288 * 200 : ℝ)),
    htend.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 200)),
    eventually_ge_atTop 1] with n hbig hnear hn
  let b := (n : ℝ) ^ kappa bg err
  have hbpos : 0 < b := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hb1 : 1 ≤ b := by
    have : (1 : ℝ) ≤ 288 * 200 := by norm_num
    exact this.trans hbig
  have hNpos : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨le_trans (by norm_num) hbig, ?_, ?_⟩
  · have hpoweq : (b ^ centrePow bg) ^ 2 = b ^ (2 * centrePow bg) := by
      rw [← pow_mul, mul_comm]
    have hdiv : b ^ (13 * Settings.power bg.p) * (b ^ (2 * centrePow bg))⁻¹ =
        (b ^ (2 * centrePow bg - 13 * Settings.power bg.p))⁻¹ := by
      have hle : 13 * Settings.power bg.p ≤ 2 * centrePow bg := by
        unfold centrePow; omega
      have hsubpow := pow_sub₀ b hbpos.ne' hle
      calc
        b ^ (13 * Settings.power bg.p) * (b ^ (2 * centrePow bg))⁻¹
            = (b ^ (2 * centrePow bg) * (b ^ (13 * Settings.power bg.p))⁻¹)⁻¹ := by
              field_simp [pow_ne_zero _ hbpos.ne']
        _ = (b ^ (2 * centrePow bg - 13 * Settings.power bg.p))⁻¹ := by
              rw [hsubpow]
    have hsub : 1 ≤ 2 * centrePow bg - 13 * Settings.power bg.p := by
      unfold centrePow; omega
    have hcmp : b ≤ b ^ (2 * centrePow bg - 13 * Settings.power bg.p) := by
      simpa using pow_le_pow_right₀ hb1 hsub
    have hinv : (b ^ (2 * centrePow bg - 13 * Settings.power bg.p))⁻¹ ≤ b⁻¹ :=
      (inv_le_inv₀ (pow_pos hbpos _) hbpos).2 hcmp
    have hbInv : b⁻¹ ≤ (288 * 200 : ℝ)⁻¹ :=
      (inv_le_inv₀ hbpos (by norm_num)).2 hbig
    have : 288 * b ^ (13 * Settings.power bg.p) * ((b ^ centrePow bg) ^ 2)⁻¹ ≤
        288 * (288 * 200 : ℝ)⁻¹ := by
      rw [hpoweq, mul_assoc, hdiv]
      exact mul_le_mul_of_nonneg_left (hinv.trans hbInv) (by norm_num)
    refine this.trans ?_
    norm_num
  · have hC : (b ^ Settings.power bg.p) ^ 16 =
        (n : ℝ) ^ (16 * (Settings.power bg.p : ℝ) * kappa bg err) := by
      dsimp [b]
      rw [← pow_mul, ← Real.rpow_natCast (n := Settings.power bg.p * 16),
        ← Real.rpow_mul hNpos.le]
      congr 1
      push_cast
      ring
    have hprod :
        (b ^ Settings.power bg.p) ^ 16 * (n : ℝ) ^ (-(9 : ℝ) / 20) =
          (n : ℝ) ^
            (-((9 : ℝ) / 20 - 16 * (Settings.power bg.p : ℝ) * kappa bg err)) := by
      rw [hC, ← Real.rpow_add hNpos]
      congr 1
      ring
    have := hnear
    rw [mul_assoc, hprod]
    simpa [mul_assoc] using this

lemma strong_centre_uniform (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr →
        R.Stopped →
        ∀ e : Edge A.n, R.G.isolated R.L e →
          R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
          (R.G.μ e).real (strongCentreBad R e bg) ≤ (1 : ℝ) / 100 * R.G.w e := by
  filter_upwards [strong_centre_numeric bg herr] with n hnum
  intro A hnA hm R hq hs e hi hw
  have hb : A.b = (n : ℝ) ^ kappa bg err := by
    have h1 : A.b = R.q.b A.n := R.scale
    have h2 : R.q.b A.n = (A.n : ℝ) ^ kappa bg err := by
      rw [hq]
      rfl
    rw [h1, h2, hnA]
  have hC : R.C = A.b ^ Settings.power bg.p := by
    change R.q.C (profilePower A) A.n = _
    rw [Settings.C, profile_eq_bg (A := A) hm.2.1 hm.2.2.1, R.scale]
  have hN : R.N = (n : ℝ) := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  have hp : profilePower A = bg.p := profile_eq_bg (A := A) hm.2.1 hm.2.2.1
  have hC13 : R.C ^ 13 = A.b ^ (13 * Settings.power bg.p) := by
    rw [hC, ← pow_mul, mul_comm]
  refine strong_centre_at R hs e hi herr hw ?_ ?_ (pQ_of_weight R hs e hi hw) ?_
  · simpa [hb] using hnum.1
  · simpa [hC13, hb] using hnum.2.1
  · simpa [hC, hb, hN] using hnum.2.2

lemma recent_ratio_numeric (bg : Background) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) * (n : ℝ) ^ ((testParams bg).a / 2) *
          (n : ℝ) ^ (-(1 : ℝ) / 1000) ≤
        (n : ℝ) ^ (-(3 : ℝ) / 2 * d2 bg) := by
  have ha : (testParams bg).a / 2 < 1 / 1000000 := by
    rw [test_a]
    have hlam := lam_small bg
    have : lam bg < 1 := hlam.trans (by norm_num)
    nlinarith
  have hd : d2 bg ≤ 1 / 2000 := min_le_right _ _
  let gap : ℝ := 1 / 1000 - (testParams bg).a / 2 - 3 / 2 * d2 bg
  have hgap : 0 < gap := by
    have : (3 : ℝ) / 2 * d2 bg ≤ 3 / 4000 := by linarith
    dsimp [gap]
    linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (log_absorb (half_pos hgap)),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (half_pos hgap)).eventually_ge_atTop 1),
    eventually_ge_atTop 3] with n hlog h1 hn
  have hN1 : (1 : ℝ) ≤ n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hNpos : 0 < (n : ℝ) := lt_of_lt_of_le (by norm_num) hN1
  have hlogle : Real.log (n : ℝ) ≤ (n : ℝ) ^ (gap / 2) := by
    by_cases hsmall : Real.log (n : ℝ) ≤ 1
    · exact hsmall.trans h1
    · have hsqrt : 1 ≤ Real.sqrt (Real.log (n : ℝ)) :=
        Real.one_le_sqrt.2 (le_of_not_ge hsmall)
      have hbase : Real.log (n : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 2 := by
        nlinarith [Real.log_nonneg hN1]
      have := mul_le_mul hbase hsqrt (by norm_num) (sq_nonneg _)
      exact (by simpa using this : Real.log (n : ℝ) ≤
        (1 + Real.log (n : ℝ)) ^ 2 * Real.sqrt (Real.log (n : ℝ))).trans hlog
  have hmul := mul_le_mul_of_nonneg_right hlogle
    (mul_nonneg (Real.rpow_nonneg hNpos.le ((testParams bg).a / 2))
      (Real.rpow_nonneg hNpos.le (-(1 : ℝ) / 1000)))
  refine (show Real.log (n : ℝ) * (n : ℝ) ^ ((testParams bg).a / 2) *
      (n : ℝ) ^ (-(1 : ℝ) / 1000) ≤
        (n : ℝ) ^ (gap / 2) * ((n : ℝ) ^ ((testParams bg).a / 2) *
          (n : ℝ) ^ (-(1 : ℝ) / 1000)) from by
      simpa [mul_assoc] using hmul).trans ?_
  rw [← mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [gap]; linarith)

lemma recent_exception_uniform (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr →
        ∀ e : Edge A.n, R.G.recent R.L e →
          R.N ^ (-R.L.a / 2) < R.G.star e →
          ∃ z ∈ Icc (-(R.G.path e).a) (R.G.path e).T,
            (R.G.μ e).real {t | R.G.Δ < |t - z|} ≤
              R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e ∧
            Icc (R.quant e (1 / 10)) (R.quant e (9 / 10)) ⊆
              Icc (z - R.G.Δ) (z + R.G.Δ) := by
  filter_upwards [recent_ratio_numeric bg] with n hratio
  intro A hnA hm R hq e hr hd
  obtain ⟨z, hz, hmass, hinc⟩ := R.recent_span hr hd
  refine ⟨z, hz, ?_, hinc⟩
  have hN : R.N = (n : ℝ) := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  have hstar : R.G.star e ≤ Real.log R.N * R.G.w e := (R.G.extra e).star_le
  have hlog : 0 < Real.log R.N := Real.log_pos R.G.N_one
  have hw : R.N ^ (-R.L.a / 2) / Real.log R.N < R.G.w e := by
    have := hd.trans_le hstar
    exact (div_lt_iff₀ hlog).2 (by simpa [mul_comm] using this)
  have hmass' : (R.G.μ e).real {t | R.G.Δ < |t - z|} ≤
      R.N ^ (-(1 / 1000 : ℝ)) := hmass
  have ha : R.L.a = (testParams bg).a := by
    change R.q.test.a = (testParams bg).a
    rw [hq]
    rfl
  have hratio' :
      Real.log R.N * R.N ^ (R.L.a / 2) * R.N ^ (-(1 : ℝ) / 1000) ≤
        R.N ^ (-(3 : ℝ) / 2 * d2 bg) := by
    simpa [hN, ha] using hratio
  have hlow : R.N ^ (-(1 / 1000 : ℝ)) ≤
      R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e := by
    have hpos : 0 < R.N ^ (-R.L.a / 2) / Real.log R.N :=
      div_pos (Real.rpow_pos_of_pos R.nn _) hlog
    have hdiv :
        R.N ^ (-(1 / 1000 : ℝ)) / (R.N ^ (-R.L.a / 2) / Real.log R.N) ≤
          R.N ^ (-(3 : ℝ) / 2 * d2 bg) := by
      have hrew :
          R.N ^ (-(1 / 1000 : ℝ)) / (R.N ^ (-R.L.a / 2) / Real.log R.N) =
            Real.log R.N * R.N ^ (R.L.a / 2) * R.N ^ (-(1 / 1000 : ℝ)) := by
        field_simp [hlog.ne']
        rw [div_eq_mul_inv, ← Real.rpow_neg R.nn.le]
        ring_nf
      rw [hrew]
      convert hratio' using 2
      ring_nf
    have := (div_le_iff₀ hpos).1 hdiv
    exact this.trans (mul_le_mul_of_nonneg_left hw.le (Real.rpow_nonneg R.nn.le _))
  exact hmass'.trans hlow

/-- Speed, point-scale, ordinary centre and recent-time exceptions, under one
threshold. Strong centre is the separate resampling bound `1/100`. -/
lemma pins_exception_with_recent (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr →
        R.Stopped → R.traceSize →
        (∀ e : Edge A.n, R.G.w e ≤ R.N ^ (7 / 10 : ℝ) →
          (R.G.μ e).real (R.speedBad e) ≤
            R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e) ∧
        (∀ e : Edge A.n,
          (R.G.μ e).real (R.pointBad e (d2 bg)) ≤
            R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e) ∧
        (∀ e : Edge A.n, R.G.isolated R.L e →
          R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
          (R.G.μ e).real (centreBad R e (d2 bg)) ≤
            R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e) ∧
        (∀ e : Edge A.n, R.G.recent R.L e →
          R.N ^ (-R.L.a / 2) < R.G.star e →
          ∃ z ∈ Icc (-(R.G.path e).a) (R.G.path e).T,
            (R.G.μ e).real {t | R.G.Δ < |t - z|} ≤
              R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e) := by
  filter_upwards [pins_exception_uniform bg herr,
    recent_exception_uniform bg herr] with n hp hr
  intro A hnA hm R hq hs ht
  refine ⟨(hp hnA hm R hq hs ht).1, (hp hnA hm R hq hs ht).2.1,
    (hp hnA hm R hq hs ht).2.2.1, ?_⟩
  intro e hre hd
  obtain ⟨z, hz, hmass, _⟩ := hr hnA hm R hq e hre hd
  exact ⟨z, hz, hmass⟩

end
end NewtonI.Physical
