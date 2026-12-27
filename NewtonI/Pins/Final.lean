import NewtonI.Pins.Budget
import NewtonI.Parameters.Select

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A) {e : Edge A.n}

lemma edge_compl_null (e : Edge A.n) :
    R.G.μ e (Icc (-(R.G.path e).d) (R.G.path e).s)ᶜ = 0 := by
  let D := (R.G.extra e).ω
  have hd : 0 < (R.G.path e).d := (R.G.path e).dd
  have hmeas : MeasurableSet (Icc (-(R.G.path e).d) (R.G.path e).s)ᶜ :=
    measurableSet_Icc.compl
  have happ := D.apply hmeas hd
  have h1 : (Icc (-(R.G.path e).d) (R.G.path e).s)ᶜ ∩
      Icc (-(R.G.path e).d) 0 = ∅ := by
    ext x
    constructor
    · intro hx
      exact (hx.1 ⟨hx.2.1, hx.2.2.trans (R.G.path e).origin⟩).elim
    · exact fun hx => hx.elim
  have h2 : (Icc (-(R.G.path e).d) (R.G.path e).s)ᶜ ∩ Ioc 0 (R.G.path e).s = ∅ := by
    ext x
    constructor
    · intro hx
      exact (hx.1 ⟨(neg_nonpos.2 hd.le).trans hx.2.1.le, hx.2.2⟩).elim
    · exact fun hx => hx.elim
  have hz : D.μ.real (Icc (-(R.G.path e).d) (R.G.path e).s)ᶜ = 0 := by
    rw [happ, h1, h2, measureReal_empty, setIntegral_empty, mul_zero, add_zero]
  haveI : IsFiniteMeasure D.μ := D.finite
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hz

lemma speedBad_mass_eq (e : Edge A.n) :
    (R.G.μ e).real (R.speedBad e) =
      (R.G.μ e).real (R.speedBad e ∩ Ioc 0 R.P.s) := by
  haveI : IsFiniteMeasure (R.G.μ e) := (R.G.extra e).ω.finite
  have hsub : R.speedBad e ⊆
      (R.speedBad e ∩ Ioc 0 R.P.s) ∪
        (Icc (-(R.G.path e).d) (R.G.path e).s)ᶜ := by
    intro t ht
    by_cases hs : t ∈ Icc (-(R.G.path e).d) (R.G.path e).s
    · left
      refine ⟨ht, ?_⟩
      have ht0 : 0 < t := by
        by_contra hle
        exact R.speedBad_off_positive e (le_of_not_gt hle) ht
      exact ⟨ht0, hs.2⟩
    · exact Or.inr hs
  have hnull := R.edge_compl_null e
  have hle : (R.G.μ e).real (R.speedBad e) ≤
      (R.G.μ e).real (R.speedBad e ∩ Ioc 0 R.P.s) := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    have : (R.G.μ e).real (Icc (-(R.G.path e).d) (R.G.path e).s)ᶜ = 0 := by
      rw [measureReal_eq_zero_iff (measure_ne_top _ _)]
      exact hnull
    linarith
  exact le_antisymm hle (measureReal_mono inter_subset_left (measure_ne_top _ _))

/-- The two-window coefficient is eventually below `N^{-2 d₂}`.
The family and the trial are fixed only after the threshold. -/
lemma spike_coeff_eventual {bg : Background} {err : ℝ} (herr : 0 < err)
    (hT : A.T = bg.T) (hH : A.H = bg.H)
    (hb : A.b = R.N ^ kappa bg err) (p : ℕ) (hpA : profilePower A = p) :
    ∀ n : ℕ, A.n = n → 3 ≤ n →
      (1 + Real.log R.N) ^ 2 * Real.sqrt (Real.log R.N) ≤ R.N ^ (d2 bg / 4) →
      (8 : ℝ) ≤ R.N ^ d2 bg →
      4 * A.b ^ (247 + 4 * p) * R.N⁻¹ +
        4 * A.b ^ (309 + 2 * p) * (1 + Real.log R.N) ^ 2 *
          Real.sqrt (Real.log R.N) * R.N ^ (-(1 : ℝ) / 6) *
          R.N ^ (lamStar bg / 2) ≤ R.N ^ (-2 * d2 bg) := by
  have hd := d2_pos bg
  have hlam : lamStar bg < 1 / 100000 := by
    have := lamStar_small bg
    norm_num at this ⊢
    linarith
  have hdsmall := d2_lt bg
  intro n hnA hn hlog h8
  subst hnA
  obtain ⟨hsp, hbp⟩ := R.pow_budget_num herr hT hH hb p hpA
  have hNpos : 0 < R.N := R.nn
  have hblock :
      4 * A.b ^ (247 + 4 * p) * R.N⁻¹ ≤ 4 * R.N ^ (-3 * d2 bg) := by
    have h1 : A.b ^ (247 + 4 * p) * R.N⁻¹ ≤ R.N ^ (d2 bg / 4) * R.N⁻¹ :=
      mul_le_mul_of_nonneg_right hbp (inv_nonneg.2 hNpos.le)
    have h2 : R.N ^ (d2 bg / 4) * R.N⁻¹ = R.N ^ (-1 + d2 bg / 4) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos]
      ring_nf
    have h3 : -1 + d2 bg / 4 ≤ -3 * d2 bg := by linarith
    have h4 : R.N ^ (-1 + d2 bg / 4) ≤ R.N ^ (-3 * d2 bg) :=
      Real.rpow_le_rpow_of_exponent_le R.one h3
    have := (h1.trans_eq h2).trans h4
    have h4nn : 0 ≤ (4 : ℝ) := by norm_num
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left this h4nn
  have hmain :
      4 * A.b ^ (309 + 2 * p) * (1 + Real.log R.N) ^ 2 *
          Real.sqrt (Real.log R.N) * R.N ^ (-(1 : ℝ) / 6) *
          R.N ^ (lamStar bg / 2) ≤ 4 * R.N ^ (-3 * d2 bg) := by
    have hlognn : 0 ≤ (1 + Real.log R.N) ^ 2 * Real.sqrt (Real.log R.N) :=
      mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    have hpow : A.b ^ (309 + 2 * p) *
        ((1 + Real.log R.N) ^ 2 * Real.sqrt (Real.log R.N)) ≤
          R.N ^ (d2 bg / 2) := by
      have hlogR : (1 + Real.log R.N) ^ 2 * Real.sqrt (Real.log R.N) ≤
          R.N ^ (d2 bg / 4) := hlog
      have := mul_le_mul hsp hlogR hlognn (Real.rpow_nonneg hNpos.le _)
      refine this.trans_eq ?_
      rw [← Real.rpow_add hNpos]
      ring_nf
    have hexp : -(1 : ℝ) / 6 + lamStar bg / 2 + d2 bg / 2 ≤ -3 * d2 bg := by
      linarith
    have hrest : R.N ^ (-(1 : ℝ) / 6) * R.N ^ (lamStar bg / 2) *
        R.N ^ (d2 bg / 2) ≤ R.N ^ (-3 * d2 bg) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith)
    have hnn : 0 ≤ R.N ^ (-(1 : ℝ) / 6) * R.N ^ (lamStar bg / 2) :=
      mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _)
    have hbound := mul_le_mul_of_nonneg_left hpow hnn
    have hbound' : (R.N ^ (-(1 : ℝ) / 6) * R.N ^ (lamStar bg / 2)) *
        (A.b ^ (309 + 2 * p) *
          ((1 + Real.log R.N) ^ 2 * Real.sqrt (Real.log R.N))) ≤
          R.N ^ (-3 * d2 bg) := by
      refine hbound.trans ?_
      convert hrest using 1
    have hreassoc :
        4 * A.b ^ (309 + 2 * p) * (1 + Real.log R.N) ^ 2 *
            Real.sqrt (Real.log R.N) * R.N ^ (-(1 : ℝ) / 6) *
            R.N ^ (lamStar bg / 2) =
          4 * ((R.N ^ (-(1 : ℝ) / 6) * R.N ^ (lamStar bg / 2)) *
            (A.b ^ (309 + 2 * p) *
              ((1 + Real.log R.N) ^ 2 * Real.sqrt (Real.log R.N)))) := by
      ring
    rw [hreassoc]
    exact mul_le_mul_of_nonneg_left hbound' (by norm_num)
  have hsum8 : 8 * R.N ^ (-3 * d2 bg) ≤ R.N ^ (-2 * d2 bg) := by
    have h8' : (8 : ℝ) ≤ R.N ^ d2 bg := h8
    have := mul_le_mul_of_nonneg_right h8' (Real.rpow_nonneg hNpos.le (-3 * d2 bg))
    refine this.trans_eq ?_
    rw [← Real.rpow_add hNpos]
    ring_nf
  have := add_le_add hblock hmain
  refine this.trans ?_
  have : 4 * R.N ^ (-3 * d2 bg) + 4 * R.N ^ (-3 * d2 bg) =
      8 * R.N ^ (-3 * d2 bg) := by ring
  rw [this]
  exact hsum8

lemma pointBad_reserved (s : R.Stopped) (a : R.weightSize) (e : Edge A.n)
    {bg : Background} {err : ℝ} (herr : 0 < err)
    (hT : A.T = bg.T) (hH : A.H = bg.H)
    (hq : R.q = qChoice bg err herr)
    (h288 : (288 : ℝ) ≤ R.N ^ (d2 bg / 4)) :
    (R.G.μ e).real (R.pointBad e (d2 bg)) / R.G.w e ≤
      R.N ^ (-(3 : ℝ) / 2 * d2 bg) := by
  have hd := d2_pos bg
  have hb : A.b = R.N ^ kappa bg err := by
    rw [R.scale, hq]
    rfl
  have hp : profilePower A = bg.p := profile_eq_bg (A := A) hT hH
  have hbud := kappa_pin_budget bg herr
  have hpow : A.b ^ (13 * Settings.power (profilePower A)) ≤
      R.N ^ (d2 bg / 4) := by
    have hκ := kappa_pos bg herr
    have hexp : kappa bg err * ((13 * Settings.power (profilePower A) : ℕ) : ℝ) ≤
        d2 bg / 4 := by
      have hcast : ((13 * Settings.power (profilePower A) : ℕ) : ℝ) =
          13 * (Settings.power bg.p : ℝ) := by
        rw [hp]
        norm_cast
      rw [hcast, mul_comm]
      exact hbud.le
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul R.nn.le]
    exact Real.rpow_le_rpow_of_exponent_le R.one hexp
  have hK : R.K ≤ R.N ^ (d2 bg / 2) := by
    rw [R.K_power]
    have := mul_le_mul h288 hpow (pow_nonneg A.bp.le _) (Real.rpow_nonneg R.nn.le _)
    refine this.trans_eq ?_
    rw [← Real.rpow_add R.nn]
    ring_nf
  have hratio := R.pointBad_ratio s a e hd
  have hN := R.nn
  refine hratio.trans ?_
  calc
    R.K * R.N ^ (-2 * d2 bg) ≤ R.N ^ (d2 bg / 2) * R.N ^ (-2 * d2 bg) :=
      mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hN.le _)
    _ = R.N ^ (-(3 : ℝ) / 2 * d2 bg) := by
      rw [← Real.rpow_add hN]
      ring_nf

/-- Finite union of reserved bad events. The count is the number of bad
kinds on one edge, not the number of edges. -/
lemma finite_bad_union {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E : ι → Set ℝ) {w d₂ N : ℝ} (hw : 0 ≤ w) (hN : 1 ≤ N) (hd : 0 < d₂)
    (hcard : (Fintype.card ι : ℝ) ≤ N ^ (d₂ / 2))
    (hE : ∀ i, μ.real (E i) ≤ N ^ (-(3 : ℝ) / 2 * d₂) * w) :
    μ.real (⋃ i, E i) ≤ N ^ (-d₂) * w := by
  have hunion : μ.real (⋃ i, E i) ≤ ∑ i, μ.real (E i) :=
    measureReal_iUnion_fintype_le _
  have hsum : ∑ i, μ.real (E i) ≤
      (Fintype.card ι : ℝ) * (N ^ (-(3 : ℝ) / 2 * d₂) * w) := by
    refine (Finset.sum_le_sum fun i _ => hE i).trans ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hpow : N ^ (d₂ / 2) * N ^ (-(3 : ℝ) / 2 * d₂) = N ^ (-d₂) := by
    rw [← Real.rpow_add (lt_of_lt_of_le (by norm_num) hN)]
    ring_nf
  refine hunion.trans (hsum.trans ?_)
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hprod : 0 ≤ N ^ (-(3 : ℝ) / 2 * d₂) * w :=
    mul_nonneg (Real.rpow_nonneg hNpos.le _) hw
  have hmul := mul_le_mul_of_nonneg_right hcard hprod
  refine hmul.trans_eq ?_
  rw [← mul_assoc, hpow]

lemma sqrtZ_le_log (e : Edge A.n) :
    Real.sqrt (R.G.path e).Z ≤ Real.sqrt (Real.log R.N) :=
  Real.sqrt_le_sqrt (R.zLog e)

/-- Speed exceptions for edges of weight at most `N^{7/10}`, on the full
event measure. `Light` is the existing occupation size condition, supplied
for large `N` by `light_eventual`. -/
lemma speed_exception_full (s : R.Stopped) (a : R.traceSize) (l : R.light)
    (e : Edge A.n) (hw : R.G.w e ≤ R.N ^ (7 / 10 : ℝ))
    {bg : Background} {err : ℝ}
    (hNdeep : boostC A * (R.G.path e).Z * R.N ^ (7 / 10 : ℝ) <
      R.N * (R.N ^ (-R.q.c)) ^ 2)
    (hlam : R.L.lamStar = lamStar bg)
    (hcoeff :
      4 * A.b ^ (247 + 4 * profilePower A) * R.N⁻¹ +
        4 * A.b ^ (309 + 2 * profilePower A) * (1 + Real.log R.N) ^ 2 *
          Real.sqrt (Real.log R.N) * R.N ^ (-(1 : ℝ) / 6) *
          R.N ^ (lamStar bg / 2) ≤ R.N ^ (-2 * d2 bg)) :
    (R.G.μ e).real (R.speedBad e) ≤ R.N ^ (-2 * d2 bg) * R.G.w e := by
  haveI : IsFiniteMeasure (R.G.μ e) := (R.G.extra e).ω.finite
  rw [R.speedBad_mass_eq e]
  by_cases hempty : R.speedBad e ∩ Ioc 0 R.P.s = ∅
  · rw [hempty, measureReal_empty]
    exact mul_nonneg (Real.rpow_nonneg R.nn.le _) (R.G.ww e).le
  · obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.2 hempty
    have htJ : t ∈ R.P.J := ⟨ht.2.1.le, ht.2.2⟩
    have hclip : max t 0 = t := max_eq_left ht.2.1.le
    have hv : R.Csp < ‖R.P.v e.l e.r t‖ := by
      simpa [speedBad, hclip] using ht.1
    have hlight := R.tested_weight s l hw hNdeep htJ hv
    have hsmall :
        2 * (2 * A.b ^ blockPow (A := A) * R.N⁻¹ +
          2 * A.b ^ spikePow (A := A) * (1 + (R.G.path e).L) ^ 2 *
            Real.sqrt (R.G.path e).Z * R.N ^ (-(1 : ℝ) / 6) *
            R.N ^ (R.L.lamStar / 2)) ≤ R.N ^ (-2 * d2 bg) := by
      have hL : (R.G.path e).L = Real.log R.N := rfl
      have hZ := R.sqrtZ_le_log e
      have hpowb : A.b ^ blockPow (A := A) = A.b ^ (247 + 4 * profilePower A) := by
        rw [blockPow_eq]
      have hpows : A.b ^ spikePow (A := A) = A.b ^ (309 + 2 * profilePower A) := by
        rw [spikePow_eq]
      rw [hL, hlam, hpowb, hpows]
      refine le_trans ?_ hcoeff
      have hrest : 0 ≤ 4 * A.b ^ (309 + 2 * profilePower A) *
          (1 + Real.log R.N) ^ 2 * R.N ^ (-(1 : ℝ) / 6) *
          R.N ^ (lamStar bg / 2) := by
        have := A.bp
        positivity
      have := mul_le_mul_of_nonneg_left hZ hrest
      -- compare sqrt Z with sqrt log
      have hcmp :
          2 * (2 * A.b ^ (247 + 4 * profilePower A) * R.N⁻¹ +
            2 * A.b ^ (309 + 2 * profilePower A) * (1 + Real.log R.N) ^ 2 *
              Real.sqrt (R.G.path e).Z * R.N ^ (-(1 : ℝ) / 6) *
              R.N ^ (lamStar bg / 2)) ≤
            4 * A.b ^ (247 + 4 * profilePower A) * R.N⁻¹ +
              4 * A.b ^ (309 + 2 * profilePower A) * (1 + Real.log R.N) ^ 2 *
                Real.sqrt (Real.log R.N) * R.N ^ (-(1 : ℝ) / 6) *
                R.N ^ (lamStar bg / 2) := by
        have := mul_le_mul_of_nonneg_left hZ
          (show 0 ≤ 4 * A.b ^ (309 + 2 * profilePower A) *
            (1 + Real.log R.N) ^ 2 * R.N ^ (-(1 : ℝ) / 6) *
            R.N ^ (lamStar bg / 2) by
              have := A.bp
              positivity)
        nlinarith
      exact hcmp
    exact R.speed_exception_small s a l e hlight hsmall

lemma speed_exception_at (s : R.Stopped) (a : R.traceSize) (l : R.light)
    {bg : Background} {err : ℝ} (herr : 0 < err)
    (hT : A.T = bg.T) (hH : A.H = bg.H)
    (hb : A.b = R.N ^ kappa bg err)
    (hlam : R.L.lamStar = lamStar bg)
    (n : ℕ) (hnA : A.n = n) (hn : 3 ≤ n)
    (hlog : (1 + Real.log R.N) ^ 2 * Real.sqrt (Real.log R.N) ≤ R.N ^ (d2 bg / 4))
    (h8 : (8 : ℝ) ≤ R.N ^ d2 bg) :
    ∀ e : Edge A.n, R.G.w e ≤ R.N ^ (7 / 10 : ℝ) →
      boostC A * (R.G.path e).Z * R.N ^ (7 / 10 : ℝ) <
        R.N * (R.N ^ (-R.q.c)) ^ 2 →
      (R.G.μ e).real (R.speedBad e) ≤ R.N ^ (-2 * d2 bg) * R.G.w e := by
  intro e hw hdeep
  have hcoeff :=
    R.spike_coeff_eventual herr hT hH hb (profilePower A) rfl n hnA hn hlog h8
  exact R.speed_exception_full (err := err) s a l e hw hdeep hlam hcoeff

/-- Ordinary centre tail on an edge with a uniform geometry comparison.
The unpaid term is `p_e Q_e`. -/
lemma centre_tail (s : R.Stopped) (e : Edge A.n)
    (U : Weights.Uniform (R.G.extra e) (R.G.τ e) R.C)
    {M : ℝ} (hm : 1 ≤ M) :
    (R.G.μ e).real {t | M * (R.G.path e).width (R.G.τ e) < |t - R.G.τ e|} ≤
      288 * R.C ^ 13 * ((M ^ 2)⁻¹ + (R.G.path e).r (R.G.τ e) * (R.G.path e).Q) *
        R.G.w e := by
  have hset : {t | M * (R.G.path e).width (R.G.τ e) < |t - R.G.τ e|} =
      Weights.Geometry.outside (R.G.τ e) (M * (R.G.path e).width (R.G.τ e)) := rfl
  rw [hset]
  exact U.tail hm

end
end NewtonI.Physical.Trial
