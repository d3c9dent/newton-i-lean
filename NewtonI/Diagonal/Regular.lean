import NewtonI.Focus.Block
import NewtonI.Focus.Cost
import NewtonI.Physical.Local
import NewtonI.Physical.Uniform
import NewtonI.Secant.Whole
import NewtonI.Sync.Graph
import NewtonI.Local.Angular

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {J : Set ℝ}
variable (S : Trial A) {Cdagger ε : ℝ}

lemma sqrt_Λ_le (e : Edge A.n) :
    Real.sqrt (R.G.extra e).Λ ≤ (R.G.extra e).Λ := by
  have hΛ := (R.G.extra e).one
  refine (Real.sqrt_le_iff).2 ⟨zero_le_one.trans hΛ, ?_⟩
  rw [sq]
  exact le_mul_of_one_le_left (zero_le_one.trans hΛ) hΛ

/-- Small exterior weights force a bounded deflection once `Q` is not tiny. -/
lemma theta_of_small_weight (s : R.Stopped) (hp : R.passing e)
    (hQ : R.N^(-R.q.c) ≤ R.G.Q e) (hw : R.G.w e ≤ R.N^(2*ε))
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1) :
    R.G.θ e ≤ 1 := by
  have hsh := Local.Edges.shape_lower R.G R.L (R.sizes s) hp.1
  have hQ2 : R.N^(-2*R.q.c) ≤ R.G.Q e ^ 2 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg R.nn.le _) hQ 2
    have heq : (R.N ^ (-R.q.c)) ^ 2 = R.N ^ (-2 * R.q.c) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul R.nn.le]
      congr 1
      ring
    rwa [heq] at h
  have hθ : 0 ≤ R.G.θ e := (R.G.θ_pos e).le
  have hcore : R.N * R.N^(-2*R.q.c) * R.G.θ e ^ 2 ≤
      R.N * R.G.Q e ^ 2 * R.G.θ e ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hQ2 R.nn.le
  have hlow : R.N^(-R.L.chi) * (R.N * R.N^(-2*R.q.c) * R.G.θ e ^ 2) ≤ R.G.w e :=
    (mul_le_mul_of_nonneg_left hcore (Real.rpow_nonneg R.nn.le _)).trans hsh
  have hpow : R.N^(-R.L.chi) * (R.N * R.N^(-2*R.q.c)) =
      R.N^(1 - R.L.chi - 2*R.q.c) := by
    nth_rw 2 [← Real.rpow_one R.N]
    rw [← Real.rpow_add R.nn, ← Real.rpow_add R.nn]
    congr 1
    ring
  have hpos : 0 < R.N^(1 - R.L.chi - 2*R.q.c) := Real.rpow_pos_of_pos R.nn _
  have hθ2 : R.G.θ e ^ 2 ≤ R.N^(2*ε + R.L.chi + 2*R.q.c - 1) := by
    have hmul : R.N^(1 - R.L.chi - 2*R.q.c) * R.G.θ e ^ 2 ≤ R.G.w e := by
      have := hlow
      rw [← mul_assoc, hpow] at this
      exact this
    have hdiv : R.G.θ e ^ 2 ≤ R.G.w e / R.N^(1 - R.L.chi - 2*R.q.c) :=
      (le_div_iff₀ hpos).2 (by rwa [mul_comm])
    refine hdiv.trans ?_
    refine (div_le_div_of_nonneg_right hw hpos.le).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg R.nn.le, ← Real.rpow_add R.nn]
    congr 1
    ring
  have : R.G.θ e ^ 2 ≤ 1 :=
    hθ2.trans (Real.rpow_le_one_of_one_le_of_nonpos R.one (by linarith))
  exact (sq_le_one_iff₀ hθ).1 this

lemma plus_scale_small (s : R.Stopped) (_hb : ¬ R.P.tiny e)
    (hw : R.G.w e ≤ R.N^(2*ε)) (hC : 2 ≤ Cdagger)
    (hd : 2 * R.q.df ≤ R.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1) :
    R.plus e / Real.sqrt (R.G.extra e).Λ ≤ 1 + Cdagger := by
  have hΛ : 1 ≤ (R.G.extra e).Λ := (R.G.extra e).one
  by_cases hp : R.passing e
  · have hp' := R.plus_price s hC (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : 2 * (1 : ℝ) * R.q.df ≤ R.q.D) e
    have hpen : R.penalty Cdagger e = 0 := by
      unfold penalty
      split_ifs with hQ
      · have hθ := R.theta_of_small_weight s hp hQ hw hexp
        have hdiv : R.G.θ e / Cdagger ≤ 1 :=
          (div_le_one (by linarith : (0 : ℝ) < Cdagger)).2 (hθ.trans (by linarith))
        exact max_eq_left (Real.log_nonpos
          (div_nonneg (R.G.θ_pos e).le (by linarith)) hdiv)
      · rfl
    simpa [hpen] using hp'
  · have hplus : R.plus e = 1 := by simp [plus, hp]
    have : R.plus e / Real.sqrt (R.G.extra e).Λ ≤ 1 := by
      rw [hplus]
      exact (div_le_one (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΛ))).2
        (Real.one_le_sqrt.mpr hΛ)
    exact this.trans (by linarith)

lemma plus_div_Λ_small (s : R.Stopped) (hb : ¬ R.P.tiny e)
    (hw : R.G.w e ≤ R.N^(2*ε)) (hC : 2 ≤ Cdagger)
    (hd : 2 * R.q.df ≤ R.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1) :
    R.plus e / (R.G.extra e).Λ ≤ 1 + Cdagger := by
  have hΛ : 1 ≤ (R.G.extra e).Λ := (R.G.extra e).one
  have hpr : 0 ≤ R.plus e := zero_le_one.trans (R.plus_one e)
  have hle : R.plus e / (R.G.extra e).Λ ≤
      R.plus e / Real.sqrt (R.G.extra e).Λ :=
    div_le_div_of_nonneg_left hpr
      (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΛ)) (R.sqrt_Λ_le e)
  exact hle.trans (R.plus_scale_small s hb hw hC hd hexp)

lemma secantScale_small
    (s : R.Stopped) (s' : S.Stopped)
    (hb : ¬ R.P.tiny e) (hb' : ¬ S.P.tiny f)
    (hw : R.G.w e ≤ R.N^(2*ε)) (hv : S.G.w f ≤ S.N^(2*ε))
    (hC : 2 ≤ Cdagger)
    (hd : 2 * R.q.df ≤ R.q.D) (hd' : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexp' : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hN : R.N = S.N) :
    R.secantScale S e f ≤ 1 + Cdagger := by
  have h1 := R.plus_div_Λ_small s hb hw hC hd hexp
  have h2 := S.plus_div_Λ_small s' hb' (by simpa [hN] using hv) hC hd' hexp'
  have hΛR : 0 < (R.G.extra e).Λ := (R.G.extra e).pos
  have hΛS : 0 < (S.G.extra f).Λ := (S.G.extra f).pos
  have hpr : 0 ≤ R.plus e := zero_le_one.trans (R.plus_one e)
  have hpf : 0 ≤ S.plus f := zero_le_one.trans (S.plus_one f)
  have hratio : R.plus e * S.plus f / ((R.G.extra e).Λ * (S.G.extra f).Λ) ≤
      (1 + Cdagger) * (1 + Cdagger) := by
    rw [← div_mul_div_comm]
    exact mul_le_mul h1 h2 (div_nonneg hpf hΛS.le) (by linarith)
  unfold secantScale
  refine (Real.sqrt_le_sqrt hratio).trans_eq ?_
  rw [← sq, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 + Cdagger)]

/-- Regular small-weight secant: a fixed multiple of `A₀ log N` times the
geometric mean of the two weights. -/
theorem regular_secant
    (s : R.Stopped) (s' : S.Stopped) (a : R.traceSize) (a' : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (hb : ¬ R.P.tiny e) (hb' : ¬ S.P.tiny f)
    (hw : R.G.w e ≤ R.N^(2*ε)) (hv : S.G.w f ≤ S.N^(2*ε))
    (hC : 2 ≤ Cdagger)
    (hd : 2 * R.q.df ≤ R.q.D) (hd' : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexp' : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hN : R.N = S.N)
    (hm : MeasurableSet J) (hj : J ⊆ R.P.J ∩ S.P.J) :
    (∫ t in J, R.kernel S e f t) ≤
      R.secantC S * (1 + Cdagger) * R.Z * Real.sqrt (R.G.w e * S.G.w f) := by
  have hsc := R.secantScale_small S s s' hb hb' hw hv hC hd hd' hexp hexp' hN
  have hfull := R.full_secant S s s' a a' hz hb hb' hm hj
  refine hfull.trans ?_
  unfold bill
  have hmul := mul_le_mul_of_nonneg_left hsc
    (mul_nonneg (R.secantC_nn S) R.Z_pos.le)
  convert mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _) using 1
  ring

end
end NewtonI.Physical.Trial
