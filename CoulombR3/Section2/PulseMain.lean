import Mathlib
import CoulombR3.Section1.Defs
import CoulombR3.Section1.Calculus
import CoulombR3.Section1.FirstMoment
import CoulombR3.Section2.Pulse
import CoulombR3.Section2.Encounter

/-!
# Section 2.3: Encounter Localization (`s:pulse`) — Full ODE & Comparison Lemmas

Formalizes the full analytic/ODE lemmas of Section 2.3 (`Coulomb_R3_readable.tex`, lines 1254–1403):
- `IsolatedPair`: an isolated pair `(y, v, u, g, E)` on `[0, s]` satisfying `(eq:iso)`.
- `lemma_2_3_pulse_energy`: Step 1a of Lemma `l:pulse` — effective two-body energy
  `H(t) = ‖u t‖² / 2 + 2 / (N ‖y t‖) + ‖y t‖²`, integral differential inequality, Gronwall
  equivalence `H(t) ≍ Q²`, and `θ_e = (N p Q²)⁻¹ ≤ C`.
- `lemma_2_3_pulse_virial`: Step 1b of Lemma `l:pulse` — virial inequality `(y · u)'` in integral
  form, Cauchy–Schwarz bound `r(t)² ≤ 2 r(a)² + 2 (t - a) ∫_a^b ‖v‖²`, linear radial growth
  `r(t) ≍ p + Q |t - τ|` (`eq:radlaw`).
- `lemma_2_3_pulse_integrals`: Steps 2–3 of Lemma `l:pulse` — impulse bound `I([0, s]) ≤ C θ_e Q`,
  first-moment bound `∫_0^s |t - τ| / (N r(t)³) dt ≤ C θ_e` (`eq:pmoment`), `D* ≍ A_e Q`,
  and tail bound (`eq:ptail`).
- `lemma_2_3_mixedpulse`: Lemma `l:mixedpulse` — `∫_J |t - τ| k(t) dt ≤ C (√(I Ĩ) + Ĩ) / Q`
  (`eq:onetau`), `∫_J (1 + |t - τ| / h_e) k(t) dt ≤ C √(w w̃)` (`eq:widthmix`), and
  `∃ t₀, ∫_J |t - t₀| k(t) dt ≤ C min(θ_e, θ̃_e)^{1/4}` when both pairs are isolated.
- `lemma_2_3_hardpredict`: Lemma `l:hardpredict` — Kepler energy conservation `H_z(t) = H_z(t₁)`,
  radial convexity impulse bound `∫_0^T (N ‖z(u)‖²)⁻¹ du ≤ C Q`, virial side estimates
  `‖z'(t₁ ± H)‖ ≥ c Q` and tail force integral `≤ C H` (`eq:keplerside`), and core comparison
  via `first_moment_estimate_forward` / `first_moment_estimate_backward` (`eq:hardimp`).
-/

open MeasureTheory Set intervalIntegral
open scoped BigOperators

namespace CoulombR3
namespace Section2

open CoulombR3.Section1

private lemma continuousOn_inner_r3 {f g : ℝ → R3} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t => inner ℝ (f t) (g t)) s :=
  ContinuousOn.inner (𝕜 := ℝ) hf hg

private lemma intervalIntegrable_inner_r3 {a b : ℝ} (hab : a ≤ b) {f g : ℝ → R3}
    (hf : ContinuousOn f (uIcc a b)) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => inner ℝ (f t) (g t)) volume a b := by
  have hcoord : (fun t => inner ℝ (f t) (g t)) =
      fun t => f t 0 * g t 0 + f t 1 * g t 1 + f t 2 * g t 2 := by
    funext t
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, mul_comm]
  rw [hcoord]
  have hm : ∀ m : Fin 3, IntervalIntegrable (fun t => f t m * g t m) volume a b := fun m =>
    (intervalIntegrable_coord hab hg m).continuousOn_mul
      ((EuclideanSpace.proj m).continuous.comp_continuousOn hf)
  exact ((hm 0).add (hm 1)).add (hm 2)

/-! ### Part 1: Isolated pair structure and Lemma `l:pulse` -/

/-- An isolated pair `(y, v, u, g, E)` on a prefix `[0, s]` satisfying `(eq:iso)`:
`y' = v`, `v = u + g`, `u' = (2/N) K(y) + E`, with `‖g‖ ≤ ε₀ Q` and `‖E‖ ≤ D₀ ‖y‖`. -/
structure IsolatedPair where
  s : ℝ
  hs : 0 ≤ s
  N : ℝ
  hN : 0 < N
  Q : ℝ
  hQ : 0 < Q
  D₀ : ℝ
  hD₀ : 0 ≤ D₀
  ε₀ : ℝ
  hε₀ : 0 ≤ ε₀
  y : ℝ → R3
  v : ℝ → R3
  u : ℝ → R3
  g : ℝ → R3
  E : ℝ → R3
  hy_cont : ContinuousOn y (Icc 0 s)
  hv_cont : ContinuousOn v (Icc 0 s)
  hu_cont : ContinuousOn u (Icc 0 s)
  hE_int : IntervalIntegrable E volume 0 s
  hy_pos : ∀ t ∈ Icc 0 s, 0 < ‖y t‖
  hy_int : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, y b - y a = ∫ t in a..b, v t
  hv_eq : ∀ t ∈ Icc 0 s, v t = u t + g t
  hg_le : ∀ t ∈ Icc 0 s, ‖g t‖ ≤ ε₀ * Q
  hE_le : ∀ t ∈ Icc 0 s, ‖E t‖ ≤ D₀ * ‖y t‖
  hu_int : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s,
    u b - u a = ∫ t in a..b, ((2 / N) • coulombK (y t) + E t)

namespace IsolatedPair

/-- Pairwise separation `r(t) = ‖y(t)‖`. -/
noncomputable def r (P : IsolatedPair) (t : ℝ) : ℝ := ‖P.y t‖

/-- Effective two-body energy `H(t) = ‖u(t)‖² / 2 + 2 / (N r(t)) + r(t)²`. -/
noncomputable def energyH (P : IsolatedPair) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖P.u t‖ ^ 2 + 2 / (P.N * P.r t) + P.r t ^ 2

lemma r_pos (P : IsolatedPair) {t : ℝ} (ht : t ∈ Icc 0 P.s) : 0 < P.r t :=
  P.hy_pos t ht

lemma energyH_pos (P : IsolatedPair) {t : ℝ} (ht : t ∈ Icc 0 P.s) : 0 < P.energyH t := by
  unfold energyH
  have hr : 0 < P.r t := P.r_pos ht
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖P.u t‖ ^ 2 := by positivity
  have h2 : 0 < 2 / (P.N * P.r t) := div_pos (by norm_num) (mul_pos P.hN hr)
  have h3 : 0 ≤ P.r t ^ 2 := sq_nonneg _
  linarith

lemma r_cont (P : IsolatedPair) : ContinuousOn P.r (Icc 0 P.s) :=
  P.hy_cont.norm

lemma coulombK_y_cont (P : IsolatedPair) :
    ContinuousOn (fun t => coulombK (P.y t)) (Icc 0 P.s) := by
  unfold coulombK
  refine ContinuousOn.smul (M := ℝ) ?_ P.hy_cont
  refine ContinuousOn.inv₀ (P.hy_cont.norm.pow 3) ?_
  intro t ht
  exact pow_ne_zero 3 (P.hy_pos t ht).ne'

lemma uDeriv_int (P : IsolatedPair) :
    IntervalIntegrable (fun t => (2 / P.N) • coulombK (P.y t) + P.E t) volume 0 P.s := by
  have h1 : ContinuousOn (fun t => (2 / P.N) • coulombK (P.y t)) (uIcc 0 P.s) := by
    rw [uIcc_of_le P.hs]
    exact ContinuousOn.smul (M := ℝ) continuousOn_const P.coulombK_y_cont
  exact h1.intervalIntegrable.add P.hE_int

/-- Exact integral change of the effective two-body energy `H(t)` on `[a, b] ⊆ [0, s]`:
the mutual Coulomb force cancels up to the perturbation `g = v - u`. -/
theorem energyH_sub (P : IsolatedPair) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s) :
    P.energyH b - P.energyH a =
      ∫ t in a..b,
        (inner ℝ (P.u t) (P.E t) - (2 / P.N) * inner ℝ (P.g t) (coulombK (P.y t)) +
          2 * inner ℝ (P.y t) (P.v t)) := by
  have hsub : Icc a b ⊆ Icc 0 P.s := Icc_subset_Icc ha.1 hb.2
  have hu_int_ab : IntervalIntegrable (fun t => (2 / P.N) • coulombK (P.y t) + P.E t) volume a b :=
    P.uDeriv_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le P.hs]; exact hsub)
  have hv_int_ab : IntervalIntegrable P.v volume a b := by
    have : ContinuousOn P.v (uIcc a b) := by rw [uIcc_of_le hab]; exact P.hv_cont.mono hsub
    exact this.intervalIntegrable
  have h1 := half_norm_sq_sub_of_integral hab hu_int_ab
    (fun t ht => P.hu_int a ha t (hsub ht))
  have h2 := inv_norm_sub_of_integral hab (P.hy_cont.mono hsub) (P.hv_cont.mono hsub)
    (fun t ht => P.hy_pos t (hsub ht)) (fun t ht => P.hy_int a ha t (hsub ht))
  have h3 := half_norm_sq_sub_of_integral hab hv_int_ab
    (fun t ht => P.hy_int a ha t (hsub ht))
  have h2' : 2 / (P.N * P.r b) - 2 / (P.N * P.r a) =
      ∫ t in a..b, (2 / P.N) * (-inner ℝ (P.v t) (coulombK (P.y t))) := by
    rw [intervalIntegral.integral_const_mul, ← h2]
    unfold r; ring
  have h3' : P.r b ^ 2 - P.r a ^ 2 = ∫ t in a..b, 2 * inner ℝ (P.y t) (P.v t) := by
    rw [intervalIntegral.integral_const_mul, ← h3]
    unfold r; ring
  -- Integrability of each piece
  have hInt1 : IntervalIntegrable (fun t => inner ℝ (P.u t) ((2 / P.N) • coulombK (P.y t) + P.E t)) volume a b := by
    have hu_u : ContinuousOn P.u (uIcc a b) := by rw [uIcc_of_le hab]; exact P.hu_cont.mono hsub
    exact intervalIntegrable_inner_r3 hab hu_u hu_int_ab
  have hInt2 : IntervalIntegrable (fun t => (2 / P.N) * (-inner ℝ (P.v t) (coulombK (P.y t)))) volume a b := by
    have hcont : ContinuousOn (fun t => (2 / P.N) * (-inner ℝ (P.v t) (coulombK (P.y t)))) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact continuousOn_const.mul (continuousOn_inner_r3 (P.hv_cont.mono hsub) (P.coulombK_y_cont.mono hsub)).neg
    exact hcont.intervalIntegrable
  have hInt3 : IntervalIntegrable (fun t => 2 * inner ℝ (P.y t) (P.v t)) volume a b := by
    have hcont : ContinuousOn (fun t => 2 * inner ℝ (P.y t) (P.v t)) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact continuousOn_const.mul (continuousOn_inner_r3 (P.hy_cont.mono hsub) (P.hv_cont.mono hsub))
    exact hcont.intervalIntegrable
  have hsum : P.energyH b - P.energyH a =
      ∫ t in a..b,
        (inner ℝ (P.u t) ((2 / P.N) • coulombK (P.y t) + P.E t) +
          (2 / P.N) * (-inner ℝ (P.v t) (coulombK (P.y t))) +
          2 * inner ℝ (P.y t) (P.v t)) := by
    unfold energyH
    have hsplit : ((1 / 2 : ℝ) * ‖P.u b‖ ^ 2 + 2 / (P.N * P.r b) + P.r b ^ 2) -
        ((1 / 2 : ℝ) * ‖P.u a‖ ^ 2 + 2 / (P.N * P.r a) + P.r a ^ 2) =
        ((1 / 2 : ℝ) * ‖P.u b‖ ^ 2 - (1 / 2 : ℝ) * ‖P.u a‖ ^ 2) +
        (2 / (P.N * P.r b) - 2 / (P.N * P.r a)) + (P.r b ^ 2 - P.r a ^ 2) := by ring
    rw [hsplit, h1, h2', h3', ← intervalIntegral.integral_add hInt1 hInt2,
      ← intervalIntegral.integral_add (hInt1.add hInt2) hInt3]
  rw [hsum]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht' : t ∈ Icc 0 P.s := hsub (by rwa [uIcc_of_le hab] at ht)
  rw [P.hv_eq t ht', inner_add_right, real_inner_smul_right, inner_add_left]
  ring

/-- Pointwise differential bound on the integrand of `energyH_sub`:
`|H'(t)| ≤ C_E H(t) + 2 ε₀² Q² + 2 ε₀ Q / (N r(t)²)` where `C_E = 3 + D₀`. -/
lemma energyH_integrand_bound (P : IsolatedPair) {t : ℝ} (ht : t ∈ Icc 0 P.s) :
    |inner ℝ (P.u t) (P.E t) - (2 / P.N) * inner ℝ (P.g t) (coulombK (P.y t)) +
        2 * inner ℝ (P.y t) (P.v t)| ≤
      (3 + P.D₀) * P.energyH t + 2 * (P.ε₀ * P.Q) ^ 2 +
        2 * (P.ε₀ * P.Q) / (P.N * P.r t ^ 2) := by
  have h1 : |inner ℝ (P.u t) (P.E t)| ≤ P.D₀ * ((1 / 2 : ℝ) * ‖P.u t‖ ^ 2 + P.r t ^ 2) := by
    have hcs := abs_real_inner_le_norm (P.u t) (P.E t)
    have hE := P.hE_le t ht
    have hmul : ‖P.u t‖ * ‖P.E t‖ ≤ P.D₀ * (‖P.u t‖ * P.r t) := by
      unfold r; nlinarith [norm_nonneg (P.u t)]
    have ham : ‖P.u t‖ * P.r t ≤ (1 / 2 : ℝ) * ‖P.u t‖ ^ 2 + P.r t ^ 2 := by
      nlinarith [sq_nonneg (‖P.u t‖ - P.r t), sq_nonneg (P.r t)]
    exact hcs.trans (hmul.trans (mul_le_mul_of_nonneg_left ham P.hD₀))
  have h2 : |(2 / P.N) * inner ℝ (P.g t) (coulombK (P.y t))| ≤
      2 * (P.ε₀ * P.Q) / (P.N * P.r t ^ 2) := by
    have h2N : 0 < 2 / P.N := div_pos (by norm_num) P.hN
    rw [abs_mul, abs_of_pos h2N]
    have hcs := abs_real_inner_le_norm (P.g t) (coulombK (P.y t))
    rw [norm_coulombK] at hcs
    have hg := P.hg_le t ht
    have hmul : ‖P.g t‖ * (‖P.y t‖ ^ 2)⁻¹ ≤ (P.ε₀ * P.Q) * (P.r t ^ 2)⁻¹ := by
      unfold r
      exact mul_le_mul_of_nonneg_right hg (inv_nonneg.mpr (sq_nonneg _))
    have hle := mul_le_mul_of_nonneg_left (hcs.trans hmul) h2N.le
    convert hle using 1
    ring
  have h3 : |2 * inner ℝ (P.y t) (P.v t)| ≤
      3 * ((1 / 2 : ℝ) * ‖P.u t‖ ^ 2 + P.r t ^ 2) + 2 * (P.ε₀ * P.Q) ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs := abs_real_inner_le_norm (P.y t) (P.v t)
    have hv : ‖P.v t‖ ≤ ‖P.u t‖ + P.ε₀ * P.Q := by
      rw [P.hv_eq t ht]
      linarith [norm_add_le (P.u t) (P.g t), P.hg_le t ht]
    have hmul : 2 * ‖P.y t‖ * ‖P.v t‖ ≤ 2 * P.r t * ‖P.u t‖ + 2 * P.r t * (P.ε₀ * P.Q) := by
      unfold r; nlinarith [norm_nonneg (P.y t)]
    have ham1 : 2 * P.r t * ‖P.u t‖ ≤ (3 / 2 : ℝ) * ‖P.u t‖ ^ 2 + (2 / 3 : ℝ) * P.r t ^ 2 := by
      nlinarith [sq_nonneg (3 * ‖P.u t‖ - 2 * P.r t)]
    have ham2 : 2 * P.r t * (P.ε₀ * P.Q) ≤ (1 / 2 : ℝ) * P.r t ^ 2 + 2 * (P.ε₀ * P.Q) ^ 2 := by
      nlinarith [sq_nonneg (P.r t - 2 * (P.ε₀ * P.Q))]
    have hcs' : 2 * |inner ℝ (P.y t) (P.v t)| ≤ 2 * ‖P.y t‖ * ‖P.v t‖ := by
      nlinarith
    nlinarith [sq_nonneg (P.r t)]
  have hH_ge : (1 / 2 : ℝ) * ‖P.u t‖ ^ 2 + P.r t ^ 2 ≤ P.energyH t := by
    unfold energyH
    have : 0 ≤ 2 / (P.N * P.r t) := div_nonneg (by norm_num) (mul_pos P.hN (P.r_pos ht)).le
    linarith
  have htri : |inner ℝ (P.u t) (P.E t) - (2 / P.N) * inner ℝ (P.g t) (coulombK (P.y t)) +
      2 * inner ℝ (P.y t) (P.v t)| ≤
      |inner ℝ (P.u t) (P.E t)| + |(2 / P.N) * inner ℝ (P.g t) (coulombK (P.y t))| +
        |2 * inner ℝ (P.y t) (P.v t)| := by
    have ha := abs_add_le (inner ℝ (P.u t) (P.E t) - (2 / P.N) * inner ℝ (P.g t) (coulombK (P.y t)))
      (2 * inner ℝ (P.y t) (P.v t))
    have hb := abs_sub (inner ℝ (P.u t) (P.E t)) ((2 / P.N) * inner ℝ (P.g t) (coulombK (P.y t)))
    linarith
  nlinarith [P.hD₀]

/-- Step 1a of Lemma `l:pulse`: Two-sided Gronwall energy comparison along `[0, s]`.
For any `a, b ∈ [0, s]`,
`H(b) ≤ (H(a) + 2 s ε₀² Q² + 2 ε₀ Q I([0, s])) * exp((3 + D₀) s)`. -/
theorem lemma_2_3_pulse_energy (P : IsolatedPair) {I_tot : ℝ}
    (hI : ∫ t in (0 : ℝ)..P.s, (P.N * P.r t ^ 2)⁻¹ ≤ I_tot)
    {a b : ℝ} (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s) :
    P.energyH b ≤
      (P.energyH a + 2 * P.s * (P.ε₀ * P.Q) ^ 2 + 2 * (P.ε₀ * P.Q) * I_tot) *
        Real.exp ((3 + P.D₀) * P.s) := by
  have hC_nn : 0 ≤ 3 + P.D₀ := by linarith [P.hD₀]
  have hNpos := P.hN; have hQpos := P.hQ; have hε0 := P.hε₀; have hs0 := P.hs
  have hI_nn : 0 ≤ I_tot := le_trans (intervalIntegral.integral_nonneg P.hs fun t _ => by positivity) hI
  have hH_cont : ContinuousOn P.energyH (Icc 0 P.s) := by
    unfold energyH
    refine ((continuousOn_const.mul (P.hu_cont.norm.pow 2)).add ?_).add (P.r_cont.pow 2)
    refine continuousOn_const.div (continuousOn_const.mul P.r_cont) ?_
    intro t ht; exact (mul_pos P.hN (P.r_pos ht)).ne'
  have hr2_int : IntervalIntegrable (fun t => (P.N * P.r t ^ 2)⁻¹) volume 0 P.s := by
    have hcont : ContinuousOn (fun t => (P.N * P.r t ^ 2)⁻¹) (uIcc 0 P.s) := by
      rw [uIcc_of_le P.hs]
      refine ContinuousOn.inv₀ (continuousOn_const.mul (P.r_cont.pow 2)) ?_
      intro t ht; exact (mul_pos P.hN (pow_pos (P.r_pos ht) 2)).ne'
    exact hcont.intervalIntegrable
  -- Helper for forward Gronwall on `[a, b]` when `a ≤ b`
  have hbound : ∀ {a₁ b₁ : ℝ}, a₁ ≤ b₁ → a₁ ∈ Icc 0 P.s → b₁ ∈ Icc 0 P.s →
      P.energyH b₁ ≤ (P.energyH a₁ + 2 * P.s * (P.ε₀ * P.Q) ^ 2 + 2 * (P.ε₀ * P.Q) * I_tot) *
        Real.exp ((3 + P.D₀) * (b₁ - a₁)) ∧
      P.energyH a₁ ≤ (P.energyH b₁ + 2 * P.s * (P.ε₀ * P.Q) ^ 2 + 2 * (P.ε₀ * P.Q) * I_tot) *
        Real.exp ((3 + P.D₀) * (b₁ - a₁)) := by
    intro a₁ b₁ hab ha₁ hb₁
    have hsub : Icc a₁ b₁ ⊆ Icc 0 P.s := Icc_subset_Icc ha₁.1 hb₁.2
    set A := P.energyH a₁ + 2 * P.s * (P.ε₀ * P.Q) ^ 2 + 2 * (P.ε₀ * P.Q) * I_tot
    have hA_nn : 0 ≤ A := by
      have := P.energyH_pos ha₁
      have : 0 ≤ 2 * P.s * (P.ε₀ * P.Q) ^ 2 := by positivity
      have : 0 ≤ 2 * (P.ε₀ * P.Q) * I_tot := by positivity
      linarith
    have hH_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a₁ b₁, P.energyH t ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hH_cont.mono hsub)
      refine ⟨max 0 M, le_max_left _ _, fun t ht => ?_⟩
      exact (le_abs_self _).trans ((hM t ht).trans (le_max_right _ _))
    have hH_int_ab : IntervalIntegrable (fun t => (3 + P.D₀) * P.energyH t) volume a₁ b₁ := by
      have : ContinuousOn (fun t => (3 + P.D₀) * P.energyH t) (uIcc a₁ b₁) := by
        rw [uIcc_of_le hab]; exact continuousOn_const.mul (hH_cont.mono hsub)
      exact this.intervalIntegrable
    have hsub_int_I : ∀ c d : ℝ, c ≤ d → c ∈ Icc 0 P.s → d ∈ Icc 0 P.s →
        ∫ t in c..d, (P.N * P.r t ^ 2)⁻¹ ≤ I_tot := by
      intro c d hcd hc hd
      have h1 : ∫ t in c..d, (P.N * P.r t ^ 2)⁻¹ ≤ ∫ t in (0 : ℝ)..P.s, (P.N * P.r t ^ 2)⁻¹ := by
        rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le P.hs]
        exact setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le P.hs).mp hr2_int)
          (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (by positivity))
          (Filter.Eventually.of_forall (Ioc_subset_Ioc hc.1 hd.2))
      exact h1.trans hI
    have hstep_diff : ∀ c d : ℝ, c ≤ d → c ∈ Icc 0 P.s → d ∈ Icc 0 P.s →
        |P.energyH d - P.energyH c| ≤
          (∫ t in c..d, (3 + P.D₀) * P.energyH t) +
            2 * P.s * (P.ε₀ * P.Q) ^ 2 + 2 * (P.ε₀ * P.Q) * I_tot := by
      intro c d hcd hc hd
      have hcd_sub : Icc c d ⊆ Icc 0 P.s := Icc_subset_Icc hc.1 hd.2
      rw [P.energyH_sub hcd hc hd]
      have hInt_rhs : IntervalIntegrable
          (fun t => (3 + P.D₀) * P.energyH t + 2 * (P.ε₀ * P.Q) ^ 2 +
            2 * (P.ε₀ * P.Q) / (P.N * P.r t ^ 2)) volume c d := by
        have h1 : ContinuousOn (fun t => (3 + P.D₀) * P.energyH t + 2 * (P.ε₀ * P.Q) ^ 2) (uIcc c d) := by
          rw [uIcc_of_le hcd]
          exact (continuousOn_const.mul (hH_cont.mono hcd_sub)).add continuousOn_const
        have h2 : IntervalIntegrable (fun t => 2 * (P.ε₀ * P.Q) / (P.N * P.r t ^ 2)) volume c d := by
          have h2' := (hr2_int.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le P.hs]; exact hcd_sub)).const_mul (2 * (P.ε₀ * P.Q))
          have hEq : (fun t => 2 * (P.ε₀ * P.Q) * (P.N * P.r t ^ 2)⁻¹) =
              fun t => 2 * (P.ε₀ * P.Q) / (P.N * P.r t ^ 2) := funext fun t => by ring
          rwa [hEq] at h2'
        exact h1.intervalIntegrable.add h2
      have hInt_lhs : IntervalIntegrable
          (fun t => inner ℝ (P.u t) (P.E t) - (2 / P.N) * inner ℝ (P.g t) (coulombK (P.y t)) +
            2 * inner ℝ (P.y t) (P.v t)) volume c d := by
        have hE_cd : IntervalIntegrable P.E volume c d :=
          P.hE_int.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le P.hs]; exact hcd_sub)
        have hu_u : ContinuousOn P.u (uIcc c d) := by rw [uIcc_of_le hcd]; exact P.hu_cont.mono hcd_sub
        have hp1 : IntervalIntegrable (fun t => inner ℝ (P.u t) (P.E t)) volume c d :=
          intervalIntegrable_inner_r3 hcd hu_u hE_cd
        have hg_cont : ContinuousOn P.g (Icc c d) := by
          refine ((P.hv_cont.mono hcd_sub).sub (P.hu_cont.mono hcd_sub)).congr fun t ht => ?_
          dsimp only [Pi.sub_apply]
          rw [P.hv_eq t (hcd_sub ht)]; abel
        have hp2 : ContinuousOn (fun t => (2 / P.N) * inner ℝ (P.g t) (coulombK (P.y t))) (uIcc c d) := by
          rw [uIcc_of_le hcd]
          exact continuousOn_const.mul (continuousOn_inner_r3 hg_cont (P.coulombK_y_cont.mono hcd_sub))
        have hp3 : ContinuousOn (fun t => 2 * inner ℝ (P.y t) (P.v t)) (uIcc c d) := by
          rw [uIcc_of_le hcd]
          exact continuousOn_const.mul (continuousOn_inner_r3 (P.hy_cont.mono hcd_sub) (P.hv_cont.mono hcd_sub))
        exact (hp1.sub hp2.intervalIntegrable).add hp3.intervalIntegrable
      have habs : |∫ t in c..d, (inner ℝ (P.u t) (P.E t) - (2 / P.N) * inner ℝ (P.g t) (coulombK (P.y t)) +
            2 * inner ℝ (P.y t) (P.v t))| ≤
          ∫ t in c..d, ((3 + P.D₀) * P.energyH t + 2 * (P.ε₀ * P.Q) ^ 2 +
            2 * (P.ε₀ * P.Q) / (P.N * P.r t ^ 2)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hcd).trans ?_
        exact intervalIntegral.integral_mono_on hcd hInt_lhs.abs hInt_rhs fun t ht =>
          P.energyH_integrand_bound (hcd_sub ht)
      have h1_int : IntervalIntegrable (fun t => (3 + P.D₀) * P.energyH t) volume c d :=
        (continuousOn_const.mul (by rw [uIcc_of_le hcd]; exact hH_cont.mono hcd_sub)).intervalIntegrable
      have h2_int : IntervalIntegrable (fun _ => 2 * (P.ε₀ * P.Q) ^ 2) volume c d :=
        intervalIntegrable_const
      have h3_int : IntervalIntegrable (fun t => 2 * (P.ε₀ * P.Q) / (P.N * P.r t ^ 2)) volume c d := by
        have h3' := (hr2_int.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le P.hs]; exact hcd_sub)).const_mul (2 * (P.ε₀ * P.Q))
        have hEq : (fun t => 2 * (P.ε₀ * P.Q) * (P.N * P.r t ^ 2)⁻¹) =
            fun t => 2 * (P.ε₀ * P.Q) / (P.N * P.r t ^ 2) := funext fun t => by ring
        rwa [hEq] at h3'
      rw [intervalIntegral.integral_add (h1_int.add h2_int) h3_int,
        intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const] at habs
      have hlen : d - c ≤ P.s := by linarith [hc.1, hd.2]
      have hconst_le : (d - c) • (2 * (P.ε₀ * P.Q) ^ 2) ≤ 2 * P.s * (P.ε₀ * P.Q) ^ 2 := by
        rw [smul_eq_mul]; nlinarith [sq_nonneg (P.ε₀ * P.Q)]
      have hI_le : ∫ t in c..d, 2 * (P.ε₀ * P.Q) / (P.N * P.r t ^ 2) ≤ 2 * (P.ε₀ * P.Q) * I_tot := by
        have hrew : (fun t => 2 * (P.ε₀ * P.Q) / (P.N * P.r t ^ 2)) =
            fun t => 2 * (P.ε₀ * P.Q) * (P.N * P.r t ^ 2)⁻¹ := by funext t; ring
        rw [hrew, intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hsub_int_I c d hcd hc hd) (by positivity)
      linarith
    constructor
    · -- Forward Gronwall on `[a₁, b₁]`
      have hgr := integral_gronwall hab hA_nn (w := fun _ => 3 + P.D₀) (φ := P.energyH)
        intervalIntegrable_const (fun _ _ => hC_nn) hH_bdd hH_int_ab (fun t ht => by
          have hd := hstep_diff a₁ t ht.1 ha₁ (hsub ht)
          have hle := (le_abs_self (P.energyH t - P.energyH a₁)).trans hd
          linarith) b₁ (right_mem_Icc.mpr hab)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b₁ - a₁)] at hgr
      exact hgr
    · -- Backward Gronwall via time reversal `τ ↦ b₁ - τ` on `[0, b₁ - a₁]`
      set L := b₁ - a₁
      have hL : 0 ≤ L := sub_nonneg.mpr hab
      set B := P.energyH b₁ + 2 * P.s * (P.ε₀ * P.Q) ^ 2 + 2 * (P.ε₀ * P.Q) * I_tot
      have hB_nn : 0 ≤ B := by
        have := P.energyH_pos hb₁
        have : 0 ≤ 2 * P.s * (P.ε₀ * P.Q) ^ 2 := by positivity
        have : 0 ≤ 2 * (P.ε₀ * P.Q) * I_tot := by positivity
        linarith
      have hrev_cont : ContinuousOn (fun τ => P.energyH (b₁ - τ)) (Icc 0 L) :=
        (hH_cont.mono hsub).comp (continuousOn_const.sub continuousOn_id)
          (fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      have hrev_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc 0 L, P.energyH (b₁ - τ) ≤ M := by
        obtain ⟨M, hMnn, hM⟩ := hH_bdd
        exact ⟨M, hMnn, fun τ hτ => hM (b₁ - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩⟩
      have hrev_int : IntervalIntegrable (fun τ => (3 + P.D₀) * P.energyH (b₁ - τ)) volume 0 L := by
        have : ContinuousOn (fun τ => (3 + P.D₀) * P.energyH (b₁ - τ)) (uIcc 0 L) := by
          rw [uIcc_of_le hL]; exact continuousOn_const.mul hrev_cont
        exact this.intervalIntegrable
      have hgr := integral_gronwall hL hB_nn (w := fun _ => 3 + P.D₀)
        (φ := fun τ => P.energyH (b₁ - τ)) intervalIntegrable_const (fun _ _ => hC_nn)
        hrev_bdd hrev_int (fun τ hτ => by
          have ht_mem : b₁ - τ ∈ Icc 0 P.s := hsub ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
          have hd := hstep_diff (b₁ - τ) b₁ (by linarith [hτ.1]) ht_mem hb₁
          have hle := (neg_le_abs (P.energyH b₁ - P.energyH (b₁ - τ))).trans hd
          have hchg : ∫ t in (b₁ - τ)..b₁, (3 + P.D₀) * P.energyH t =
              ∫ u in (0 : ℝ)..τ, (3 + P.D₀) * P.energyH (b₁ - u) := by
            have := intervalIntegral.integral_comp_sub_left (fun t => (3 + P.D₀) * P.energyH t) b₁
              (a := (0 : ℝ)) (b := τ)
            simp [this]
          linarith) L (right_mem_Icc.mpr hL)
      have hsub_eq : b₁ - L = a₁ := by unfold L; ring
      rw [hsub_eq, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm L] at hgr
      exact hgr
  rcases le_total a b with hab | hba
  · have h1 := (hbound hab ha hb).1
    have hexp : Real.exp ((3 + P.D₀) * (b - a)) ≤ Real.exp ((3 + P.D₀) * P.s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ha.1, hb.2]) hC_nn)
    have hnn : 0 ≤ P.energyH a + 2 * P.s * (P.ε₀ * P.Q) ^ 2 + 2 * (P.ε₀ * P.Q) * I_tot := by
      have := P.energyH_pos ha; positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hexp hnn)
  · have h1 := (hbound hba hb ha).2
    have hexp : Real.exp ((3 + P.D₀) * (a - b)) ≤ Real.exp ((3 + P.D₀) * P.s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hb.1, ha.2]) hC_nn)
    have hnn : 0 ≤ P.energyH a + 2 * P.s * (P.ε₀ * P.Q) ^ 2 + 2 * (P.ε₀ * P.Q) * I_tot := by
      have := P.energyH_pos ha; positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hexp hnn)

/-- Step 1b of Lemma `l:pulse`: Virial lower bound on any subinterval `[a, b] ⊆ [0, s]`:
`(y · u)(b) - (y · u)(a) ≥ ∫_a^b (‖u‖² + 2 / (N r) - ‖g‖ ‖u‖ - D(t) r²)`. -/
theorem virial_sub_ge_time (P : IsolatedPair) {a b : ℝ} (hab : a ≤ b)
    {D : ℝ → ℝ} (hD : IntervalIntegrable (fun t => D t * P.r t ^ 2) volume a b)
    (hE : ∀ t ∈ Icc a b, ‖P.E t‖ ≤ D t * P.r t)
    (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s) :
    ∫ t in a..b, (‖P.u t‖ ^ 2 + 2 / (P.N * P.r t) - (P.ε₀ * P.Q) * ‖P.u t‖ - D t * P.r t ^ 2) ≤
      inner ℝ (P.y b) (P.u b) - inner ℝ (P.y a) (P.u a) := by
  have hsub : Icc a b ⊆ Icc 0 P.s := Icc_subset_Icc ha.1 hb.2
  have hv_int : IntervalIntegrable P.v volume a b := by
    have : ContinuousOn P.v (uIcc a b) := by rw [uIcc_of_le hab]; exact P.hv_cont.mono hsub
    exact this.intervalIntegrable
  have hu_int : IntervalIntegrable (fun t => (2 / P.N) • coulombK (P.y t) + P.E t) volume a b :=
    P.uDeriv_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le P.hs]; exact hsub)
  rw [inner_sub_inner_of_integral hab hv_int hu_int
    (fun t ht => P.hy_int a ha t (hsub ht)) (fun t ht => P.hu_int a ha t (hsub ht))]
  have hInt_lhs : IntervalIntegrable
      (fun t => ‖P.u t‖ ^ 2 + 2 / (P.N * P.r t) - (P.ε₀ * P.Q) * ‖P.u t‖ - D t * P.r t ^ 2) volume a b := by
    have hcont : ContinuousOn
        (fun t => ‖P.u t‖ ^ 2 + 2 / (P.N * P.r t) - (P.ε₀ * P.Q) * ‖P.u t‖) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact (((P.hu_cont.mono hsub).norm.pow 2).add
        (continuousOn_const.div (continuousOn_const.mul (P.r_cont.mono hsub))
          fun t ht => (mul_pos P.hN (P.r_pos (hsub ht))).ne')).sub
        (continuousOn_const.mul (P.hu_cont.mono hsub).norm)
    exact hcont.intervalIntegrable.sub hD
  have hInt_rhs : IntervalIntegrable
      (fun t => inner ℝ (P.v t) (P.u t) + inner ℝ (P.y t) ((2 / P.N) • coulombK (P.y t) + P.E t)) volume a b := by
    have hp1 : ContinuousOn (fun t => inner ℝ (P.v t) (P.u t)) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact continuousOn_inner_r3 (P.hv_cont.mono hsub) (P.hu_cont.mono hsub)
    have hy_u : ContinuousOn P.y (uIcc a b) := by rw [uIcc_of_le hab]; exact P.hy_cont.mono hsub
    exact hp1.intervalIntegrable.add (intervalIntegrable_inner_r3 hab hy_u hu_int)
  refine intervalIntegral.integral_mono_on hab hInt_lhs hInt_rhs fun t ht => ?_
  have ht' : t ∈ Icc 0 P.s := hsub ht
  rw [P.hv_eq t ht', inner_add_left, real_inner_self_eq_norm_sq, inner_add_right,
    real_inner_smul_right, inner_coulombK_self]
  have hg_in : -(P.ε₀ * P.Q) * ‖P.u t‖ ≤ inner ℝ (P.g t) (P.u t) := by
    have h1 := neg_abs_le (inner ℝ (P.g t) (P.u t))
    have h2 := abs_real_inner_le_norm (P.g t) (P.u t)
    have h3 : ‖P.g t‖ * ‖P.u t‖ ≤ (P.ε₀ * P.Q) * ‖P.u t‖ :=
      mul_le_mul_of_nonneg_right (P.hg_le t ht') (norm_nonneg _)
    linarith
  have hE_in : -(D t * P.r t ^ 2) ≤ inner ℝ (P.y t) (P.E t) := by
    have h1 := neg_abs_le (inner ℝ (P.y t) (P.E t))
    have h2 := abs_real_inner_le_norm (P.y t) (P.E t)
    have h3 : ‖P.y t‖ * ‖P.E t‖ ≤ D t * P.r t ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left (hE t ht) (norm_nonneg (P.y t))
      simpa [r, pow_two, mul_left_comm] using hh
    linarith
  have hK_eq : 2 / P.N * ‖P.y t‖⁻¹ = 2 / (P.N * P.r t) := by unfold r; ring
  linarith

/-- Step 1b of Lemma `l:pulse`: Virial lower bound on any subinterval `[a, b] ⊆ [0, s]`:
`(y · u)(b) - (y · u)(a) ≥ ∫_a^b (‖u‖² + 2 / (N r) - ‖g‖ ‖u‖ - D₀ r²)`. -/
theorem virial_sub_ge (P : IsolatedPair) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s) :
    ∫ t in a..b, (‖P.u t‖ ^ 2 + 2 / (P.N * P.r t) - (P.ε₀ * P.Q) * ‖P.u t‖ - P.D₀ * P.r t ^ 2) ≤
      inner ℝ (P.y b) (P.u b) - inner ℝ (P.y a) (P.u a) := by
  have hsub : Icc a b ⊆ Icc 0 P.s := Icc_subset_Icc ha.1 hb.2
  have hint : IntervalIntegrable (fun t => P.D₀ * P.r t ^ 2) volume a b :=
    (continuousOn_const.mul ((P.r_cont.mono hsub).pow 2)).intervalIntegrable_of_Icc hab
  exact P.virial_sub_ge_time hab hint (fun t ht => P.hE_le t (hsub ht)) ha hb

/-- Step 2 of Lemma `l:pulse`: From the linear radial law `c (p + Q |t - τ|) ≤ r(t)` on `[0, s]`,
deduce both the impulse bound `I([0, s]) ≤ 2 c⁻² θ_e Q` and the first-moment bound
`∫_0^s |t - τ| / (N r(t)³) dt ≤ c⁻³ θ_e` (`eq:pmoment`). -/
theorem lemma_2_3_pulse_integrals {N p Q c τ s : ℝ} {r : ℝ → ℝ}
    (hN : 0 < N) (hp : 0 < p) (hQ : 0 < Q) (hc : 0 < c) (hs : 0 ≤ s)
    (hτ : τ ∈ Icc 0 s)
    (hr_cont : ContinuousOn r (Icc 0 s))
    (hr_lo : ∀ t ∈ Icc 0 s, c * (p + Q * |t - τ|) ≤ r t) :
    (∫ t in (0 : ℝ)..s, (N * r t ^ 2)⁻¹ ≤ (2 / c ^ 2) * pulseTheta N p Q * Q) ∧
    (∫ t in (0 : ℝ)..s, |t - τ| / (N * r t ^ 3) ≤ (1 / c ^ 3) * pulseTheta N p Q) := by
  have hr_pos : ∀ t ∈ Icc 0 s, 0 < r t := fun t ht =>
    lt_of_lt_of_le (mul_pos hc (by positivity)) (hr_lo t ht)
  -- Helper: `∫_0^L (p + Q u)^{-2} du ≤ 1 / (p Q)`
  have hint_sq : ∀ L : ℝ, 0 ≤ L → ∫ u in (0 : ℝ)..L, (p + Q * u)⁻¹ ^ 2 ≤ 1 / (p * Q) := by
    intro L hL
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) L,
        HasDerivAt (fun x => -(Q * (p + Q * x))⁻¹) ((p + Q * u)⁻¹ ^ 2) u := by
      intro u hu
      have hpos : 0 < p + Q * u := by nlinarith [hu.1]
      have hlin : HasDerivAt (fun x => Q * (p + Q * x)) (Q ^ 2) u := by
        have h1 : HasDerivAt (fun x => p + Q * x) Q u := by
          simpa using ((hasDerivAt_id u).const_mul Q).const_add p
        convert h1.const_mul Q using 1; ring
      have hinv := (hlin.inv (mul_pos hQ hpos).ne').neg
      convert hinv using 1
      field_simp [hQ.ne', hpos.ne']
    have hcont : ContinuousOn (fun x => -(Q * (p + Q * x))⁻¹) (Icc 0 L) := by
      refine (ContinuousOn.inv₀ (continuousOn_const.mul
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))) ?_).neg
      intro x hx; change Q * (p + Q * x) ≠ 0; have hx0 := hx.1; positivity
    have hint : IntervalIntegrable (fun u => (p + Q * u)⁻¹ ^ 2) volume 0 L := by
      have : ContinuousOn (fun u => (p + Q * u)⁻¹ ^ 2) (uIcc 0 L) := by
        rw [uIcc_of_le hL]
        refine (ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_).pow 2
        intro x hx; change p + Q * x ≠ 0; have hx0 := hx.1; positivity
      exact this.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hcont hderiv hint]
    have hnonneg : 0 ≤ (Q * (p + Q * L))⁻¹ := inv_nonneg.mpr (by positivity)
    have h0 : (Q * (p + Q * 0))⁻¹ = 1 / (p * Q) := by simp [one_div, mul_comm]
    linarith
  -- Helper: `∫_0^L u / (p + Q u)^3 du ≤ 1 / (2 p Q²)`
  have hint_mom : ∀ L : ℝ, 0 ≤ L → ∫ u in (0 : ℝ)..L, u / (p + Q * u) ^ 3 ≤ 1 / (2 * p * Q ^ 2) := by
    intro L hL
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) L,
        HasDerivAt (fun x => -(p + 2 * Q * x) / (2 * Q ^ 2 * (p + Q * x) ^ 2))
          (u / (p + Q * u) ^ 3) u := by
      intro u hu
      have hpos : 0 < p + Q * u := by nlinarith [hu.1]
      have hnum : HasDerivAt (fun x => -(p + 2 * Q * x)) (-(2 * Q)) u := by
        have h1 : HasDerivAt (fun x => p + 2 * Q * x) (2 * Q) u := by
          simpa using ((hasDerivAt_id u).const_mul (2 * Q)).const_add p
        exact h1.neg
      have hden : HasDerivAt (fun x => 2 * Q ^ 2 * (p + Q * x) ^ 2)
          (4 * Q ^ 3 * (p + Q * u)) u := by
        have h1 : HasDerivAt (fun x => p + Q * x) Q u := by
          simpa using ((hasDerivAt_id u).const_mul Q).const_add p
        convert (h1.pow 2).const_mul (2 * Q ^ 2) using 1; ring
      have hq := hnum.div hden (mul_pos (by positivity) (pow_pos hpos 2)).ne'
      convert hq using 1
      field_simp [hQ.ne', hpos.ne']; ring
    have hcont : ContinuousOn (fun x => -(p + 2 * Q * x) / (2 * Q ^ 2 * (p + Q * x) ^ 2)) (Icc 0 L) := by
      refine (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).neg.div
        (continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)) ?_
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      change 2 * Q ^ 2 * (p + Q * x) ^ 2 ≠ 0
      positivity
    have hint : IntervalIntegrable (fun u => u / (p + Q * u) ^ 3) volume 0 L := by
      have : ContinuousOn (fun u => u / (p + Q * u) ^ 3) (uIcc 0 L) := by
        rw [uIcc_of_le hL]
        exact continuousOn_id.div ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 3)
          fun x hx => pow_ne_zero 3 (by have hx0 : 0 ≤ x := hx.1; change p + Q * x ≠ 0; positivity)
      exact this.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hcont hderiv hint]
    have hL_le : -(p + 2 * Q * L) / (2 * Q ^ 2 * (p + Q * L) ^ 2) ≤ 0 := by
      rw [div_nonpos_iff]; right; exact ⟨by nlinarith, by positivity⟩
    have h0 : -(-(p + 2 * Q * 0) / (2 * Q ^ 2 * (p + Q * 0) ^ 2)) = 1 / (2 * p * Q ^ 2) := by
      simp only [mul_zero, add_zero, neg_div, neg_neg]
      field_simp [hp.ne', hQ.ne']
    linarith
  constructor
  · -- Impulse bound `∫_0^s (N r(t)²)^{-1} ≤ (2/c²) θ_e Q`
    have hInt_r : IntervalIntegrable (fun t => (N * r t ^ 2)⁻¹) volume 0 s := by
      have : ContinuousOn (fun t => (N * r t ^ 2)⁻¹) (uIcc 0 s) := by
        rw [uIcc_of_le hs]
        exact ContinuousOn.inv₀ (continuousOn_const.mul (hr_cont.pow 2))
          fun t ht => (mul_pos hN (pow_pos (hr_pos t ht) 2)).ne'
      exact this.intervalIntegrable
    have hInt_maj : IntervalIntegrable (fun t => (N * (c * (p + Q * |t - τ|)) ^ 2)⁻¹) volume 0 s := by
      have : ContinuousOn (fun t => (N * (c * (p + Q * |t - τ|)) ^ 2)⁻¹) (uIcc 0 s) := by
        rw [uIcc_of_le hs]
        refine ContinuousOn.inv₀ (continuousOn_const.mul ((continuousOn_const.mul
          (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs))).pow 2)) ?_
        intro t _; change N * (c * (p + Q * |t - τ|)) ^ 2 ≠ 0; positivity
      exact this.intervalIntegrable
    have hmono : ∫ t in (0 : ℝ)..s, (N * r t ^ 2)⁻¹ ≤
        ∫ t in (0 : ℝ)..s, (N * (c * (p + Q * |t - τ|)) ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on hs hInt_r hInt_maj fun t ht => ?_
      exact inv_anti₀ (mul_pos hN (pow_pos (mul_pos hc (by positivity)) 2))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hr_lo t ht) 2) hN.le)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hInt_maj.mono_set (by rw [uIcc_of_le hτ.1, uIcc_of_le hs]; exact Icc_subset_Icc le_rfl hτ.2))
      (hInt_maj.mono_set (by rw [uIcc_of_le hτ.2, uIcc_of_le hs]; exact Icc_subset_Icc hτ.1 le_rfl))).symm
    -- Left piece `[0, τ]`
    have hL : ∫ t in (0 : ℝ)..τ, (N * (c * (p + Q * |t - τ|)) ^ 2)⁻¹ ≤ (N * c ^ 2)⁻¹ * (1 / (p * Q)) := by
      have hcongr : ∫ t in (0 : ℝ)..τ, (N * (c * (p + Q * |t - τ|)) ^ 2)⁻¹ =
          (N * c ^ 2)⁻¹ * ∫ t in (0 : ℝ)..τ, (p + Q * (τ - t))⁻¹ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hτ.1] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, mul_pow, ← mul_assoc, mul_inv, inv_pow]
      rw [hcongr]
      have hchg : ∫ t in (0 : ℝ)..τ, (p + Q * (τ - t))⁻¹ ^ 2 = ∫ u in (0 : ℝ)..τ, (p + Q * u)⁻¹ ^ 2 := by
        have := intervalIntegral.integral_comp_sub_left (fun u => (p + Q * u)⁻¹ ^ 2) τ (a := (0 : ℝ)) (b := τ)
        simpa using this
      rw [hchg]
      exact mul_le_mul_of_nonneg_left (hint_sq τ hτ.1) (by positivity)
    -- Right piece `[τ, s]`
    have hR : ∫ t in τ..s, (N * (c * (p + Q * |t - τ|)) ^ 2)⁻¹ ≤ (N * c ^ 2)⁻¹ * (1 / (p * Q)) := by
      have hcongr : ∫ t in τ..s, (N * (c * (p + Q * |t - τ|)) ^ 2)⁻¹ =
          (N * c ^ 2)⁻¹ * ∫ t in τ..s, (p + Q * (t - τ))⁻¹ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hτ.2] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), mul_pow, ← mul_assoc, mul_inv, inv_pow]
      rw [hcongr]
      have hchg : ∫ t in τ..s, (p + Q * (t - τ))⁻¹ ^ 2 = ∫ u in (0 : ℝ)..(s - τ), (p + Q * u)⁻¹ ^ 2 := by
        have := intervalIntegral.integral_comp_sub_right (fun u => (p + Q * u)⁻¹ ^ 2) τ (a := τ) (b := s)
        simpa using this
      rw [hchg]
      exact mul_le_mul_of_nonneg_left (hint_sq (s - τ) (sub_nonneg.mpr hτ.2)) (by positivity)
    have hfinal : (N * c ^ 2)⁻¹ * (1 / (p * Q)) + (N * c ^ 2)⁻¹ * (1 / (p * Q)) =
        (2 / c ^ 2) * pulseTheta N p Q * Q := by
      unfold pulseTheta; field_simp [hN.ne', hp.ne', hQ.ne', hc.ne']; ring
    linarith
  · -- First moment bound `∫_0^s |t - τ| / (N r(t)³) ≤ (1/c³) θ_e`
    have hInt_r : IntervalIntegrable (fun t => |t - τ| / (N * r t ^ 3)) volume 0 s := by
      have : ContinuousOn (fun t => |t - τ| / (N * r t ^ 3)) (uIcc 0 s) := by
        rw [uIcc_of_le hs]
        exact (continuousOn_id.sub continuousOn_const).abs.div
          (continuousOn_const.mul (hr_cont.pow 3))
          fun t ht => (mul_pos hN (pow_pos (hr_pos t ht) 3)).ne'
      exact this.intervalIntegrable
    have hInt_maj : IntervalIntegrable (fun t => |t - τ| / (N * (c * (p + Q * |t - τ|)) ^ 3)) volume 0 s := by
      have : ContinuousOn (fun t => |t - τ| / (N * (c * (p + Q * |t - τ|)) ^ 3)) (uIcc 0 s) := by
        rw [uIcc_of_le hs]
        refine (continuousOn_id.sub continuousOn_const).abs.div (continuousOn_const.mul
          ((continuousOn_const.mul (continuousOn_const.add
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs))).pow 3)) ?_
        intro t _; change N * (c * (p + Q * |t - τ|)) ^ 3 ≠ 0; positivity
      exact this.intervalIntegrable
    have hmono : ∫ t in (0 : ℝ)..s, |t - τ| / (N * r t ^ 3) ≤
        ∫ t in (0 : ℝ)..s, |t - τ| / (N * (c * (p + Q * |t - τ|)) ^ 3) := by
      refine intervalIntegral.integral_mono_on hs hInt_r hInt_maj fun t ht => ?_
      exact div_le_div_of_nonneg_left (abs_nonneg _)
        (mul_pos hN (pow_pos (mul_pos hc (by positivity)) 3))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hr_lo t ht) 3) hN.le)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hInt_maj.mono_set (by rw [uIcc_of_le hτ.1, uIcc_of_le hs]; exact Icc_subset_Icc le_rfl hτ.2))
      (hInt_maj.mono_set (by rw [uIcc_of_le hτ.2, uIcc_of_le hs]; exact Icc_subset_Icc hτ.1 le_rfl))).symm
    have hL : ∫ t in (0 : ℝ)..τ, |t - τ| / (N * (c * (p + Q * |t - τ|)) ^ 3) ≤
        (N * c ^ 3)⁻¹ * (1 / (2 * p * Q ^ 2)) := by
      have hcongr : ∫ t in (0 : ℝ)..τ, |t - τ| / (N * (c * (p + Q * |t - τ|)) ^ 3) =
          (N * c ^ 3)⁻¹ * ∫ t in (0 : ℝ)..τ, (τ - t) / (p + Q * (τ - t)) ^ 3 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hτ.1] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, mul_pow, ← mul_assoc, div_mul_eq_div_div,
          div_eq_inv_mul, div_eq_inv_mul]
        ring
      rw [hcongr]
      have hchg : ∫ t in (0 : ℝ)..τ, (τ - t) / (p + Q * (τ - t)) ^ 3 =
          ∫ u in (0 : ℝ)..τ, u / (p + Q * u) ^ 3 := by
        have := intervalIntegral.integral_comp_sub_left (fun u => u / (p + Q * u) ^ 3) τ (a := (0 : ℝ)) (b := τ)
        simpa using this
      rw [hchg]
      exact mul_le_mul_of_nonneg_left (hint_mom τ hτ.1) (by positivity)
    have hR : ∫ t in τ..s, |t - τ| / (N * (c * (p + Q * |t - τ|)) ^ 3) ≤
        (N * c ^ 3)⁻¹ * (1 / (2 * p * Q ^ 2)) := by
      have hcongr : ∫ t in τ..s, |t - τ| / (N * (c * (p + Q * |t - τ|)) ^ 3) =
          (N * c ^ 3)⁻¹ * ∫ t in τ..s, (t - τ) / (p + Q * (t - τ)) ^ 3 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hτ.2] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), mul_pow, ← mul_assoc, div_mul_eq_div_div,
          div_eq_inv_mul, div_eq_inv_mul]
        ring
      rw [hcongr]
      have hchg : ∫ t in τ..s, (t - τ) / (p + Q * (t - τ)) ^ 3 =
          ∫ u in (0 : ℝ)..(s - τ), u / (p + Q * u) ^ 3 := by
        have := intervalIntegral.integral_comp_sub_right (fun u => u / (p + Q * u) ^ 3) τ (a := τ) (b := s)
        simpa using this
      rw [hchg]
      exact mul_le_mul_of_nonneg_left (hint_mom (s - τ) (sub_nonneg.mpr hτ.2)) (by positivity)
    have hfinal : (N * c ^ 3)⁻¹ * (1 / (2 * p * Q ^ 2)) + (N * c ^ 3)⁻¹ * (1 / (2 * p * Q ^ 2)) =
        (1 / c ^ 3) * pulseTheta N p Q := by
      unfold pulseTheta; field_simp [hN.ne', hp.ne', hQ.ne', hc.ne']; ring
    linarith

end IsolatedPair

/-! ### Part 2: Lemma `l:mixedpulse` -/

/-- Lemma `l:mixedpulse` (`eq:onetau`): If the first pair is isolated (`c (p + Q |t - τ|) ≤ r(t)`),
and the secant kernel satisfies `k(t) ≤ C_k / N * (1 / (r(t)² r̃(t)) + 1 / (r(t) r̃(t)²))`, then
`∫_0^s |t - τ| k(t) dt ≤ (C_k / (c Q)) * (√(I Ĩ) + Ĩ)`. -/
theorem lemma_2_3_mixedpulse_onetau {N p Q c τ s C_k I I_tilde : ℝ}
    {r r_tilde k : ℝ → ℝ}
    (hN : 0 < N) (hp : 0 < p) (hQ : 0 < Q) (hc : 0 < c) (hs : 0 ≤ s) (hCk : 0 ≤ C_k)
    (hr_cont : ContinuousOn r (Icc 0 s)) (hrt_cont : ContinuousOn r_tilde (Icc 0 s))
    (hr_lo : ∀ t ∈ Icc 0 s, c * (p + Q * |t - τ|) ≤ r t)
    (hrt_pos : ∀ t ∈ Icc 0 s, 0 < r_tilde t)
    (hk_int : IntervalIntegrable k volume 0 s)
    (hk_le : ∀ t ∈ Icc 0 s, k t ≤ C_k / N * ((r t ^ 2 * r_tilde t)⁻¹ + (r t * r_tilde t ^ 2)⁻¹))
    (hI : ∫ t in (0 : ℝ)..s, (N * r t ^ 2)⁻¹ ≤ I)
    (hIt : ∫ t in (0 : ℝ)..s, (N * r_tilde t ^ 2)⁻¹ ≤ I_tilde) :
    ∫ t in (0 : ℝ)..s, |t - τ| * k t ≤ (C_k / (c * Q)) * (Real.sqrt (I * I_tilde) + I_tilde) := by
  have hr_pos : ∀ t ∈ Icc 0 s, 0 < r t := fun t ht =>
    lt_of_lt_of_le (mul_pos hc (by positivity)) (hr_lo t ht)
  have hInt_lhs : IntervalIntegrable (fun t => |t - τ| * k t) volume 0 s := by
    have hcont : ContinuousOn (fun t => |t - τ|) (uIcc 0 s) :=
      (continuousOn_id.sub continuousOn_const).abs
    exact hk_int.continuousOn_mul hcont
  have hInt_rrt : IntervalIntegrable (fun t => (N * r t * r_tilde t)⁻¹) volume 0 s := by
    have hcont : ContinuousOn (fun t => (N * r t * r_tilde t)⁻¹) (uIcc 0 s) := by
      rw [uIcc_of_le hs]
      exact ContinuousOn.inv₀ ((continuousOn_const.mul hr_cont).mul hrt_cont)
        fun t ht => (mul_pos (mul_pos hN (hr_pos t ht)) (hrt_pos t ht)).ne'
    exact hcont.intervalIntegrable
  have hInt_rt2 : IntervalIntegrable (fun t => (N * r_tilde t ^ 2)⁻¹) volume 0 s := by
    have hcont : ContinuousOn (fun t => (N * r_tilde t ^ 2)⁻¹) (uIcc 0 s) := by
      rw [uIcc_of_le hs]
      exact ContinuousOn.inv₀ (continuousOn_const.mul (hrt_cont.pow 2))
        fun t ht => (mul_pos hN (pow_pos (hrt_pos t ht) 2)).ne'
    exact hcont.intervalIntegrable
  have hInt_r2 : IntervalIntegrable (fun t => (N * r t ^ 2)⁻¹) volume 0 s := by
    have hcont : ContinuousOn (fun t => (N * r t ^ 2)⁻¹) (uIcc 0 s) := by
      rw [uIcc_of_le hs]
      exact ContinuousOn.inv₀ (continuousOn_const.mul (hr_cont.pow 2))
        fun t ht => (mul_pos hN (pow_pos (hr_pos t ht) 2)).ne'
    exact hcont.intervalIntegrable
  have hpw : ∫ t in (0 : ℝ)..s, |t - τ| * k t ≤
      (C_k / (c * Q)) * (∫ t in (0 : ℝ)..s, ((N * r t * r_tilde t)⁻¹ + (N * r_tilde t ^ 2)⁻¹)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs hInt_lhs ((hInt_rrt.add hInt_rt2).const_mul _) fun t ht => ?_
    have ht_le : |t - τ| ≤ r t / (c * Q) := pulse_time_le_radius hc hQ hp.le (hr_lo t ht)
    have hrt_p : 0 < r_tilde t := hrt_pos t ht
    have hr_p : 0 < r t := hr_pos t ht
    have hk_t := hk_le t ht
    have h1 : |t - τ| * k t ≤ (r t / (c * Q)) * (C_k / N * ((r t ^ 2 * r_tilde t)⁻¹ + (r t * r_tilde t ^ 2)⁻¹)) := by
      by_cases hkn : 0 ≤ k t
      · exact mul_le_mul ht_le hk_t hkn (div_nonneg hr_p.le (mul_pos hc hQ).le)
      · have hneg : |t - τ| * k t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (le_of_not_ge hkn)
        have hpos : 0 ≤ (r t / (c * Q)) * (C_k / N * ((r t ^ 2 * r_tilde t)⁻¹ + (r t * r_tilde t ^ 2)⁻¹)) := by
          positivity
        linarith
    convert h1 using 1
    field_simp [hN.ne', hr_p.ne', hrt_p.ne', hc.ne', hQ.ne']
  -- Cauchy-Schwarz: `∫ 1/(N r r̃) ≤ √(I Ĩ)`
  have hCS : ∫ t in (0 : ℝ)..s, (N * r t * r_tilde t)⁻¹ ≤ Real.sqrt (I * I_tilde) := by
    have hI_nn : 0 ≤ I := le_trans (intervalIntegral.integral_nonneg hs fun t _ => by positivity) hI
    have hIt_nn : 0 ≤ I_tilde := le_trans (intervalIntegral.integral_nonneg hs fun t _ => by positivity) hIt
    -- Elementary Cauchy-Schwarz via AM-GM for every `ε > 0`, or directly via quadratic discriminant:
    -- `∀ λ : ℝ, 0 ≤ ∫ (λ / (√N r) - 1 / (√N r̃))² = λ² I_0 - 2 λ J_0 + Ĩ_0`
    set J₀ := ∫ t in (0 : ℝ)..s, (N * r t * r_tilde t)⁻¹
    set I₀ := ∫ t in (0 : ℝ)..s, (N * r t ^ 2)⁻¹
    set It₀ := ∫ t in (0 : ℝ)..s, (N * r_tilde t ^ 2)⁻¹
    have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * I₀ - 2 * lam * J₀ + It₀ := by
      intro lam
      have hEq : lam ^ 2 * I₀ - 2 * lam * J₀ + It₀ =
          ∫ t in (0 : ℝ)..s, (lam * (Real.sqrt N * r t)⁻¹ - (Real.sqrt N * r_tilde t)⁻¹) ^ 2 := by
        have hlin : (fun t => (lam * (Real.sqrt N * r t)⁻¹ - (Real.sqrt N * r_tilde t)⁻¹) ^ 2) =
            fun t => lam ^ 2 * (N * r t ^ 2)⁻¹ - 2 * lam * (N * r t * r_tilde t)⁻¹ + (N * r_tilde t ^ 2)⁻¹ := by
          funext t
          have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
          have hmulN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
          have h1 : (Real.sqrt N * r t)⁻¹ ^ 2 = (N * r t ^ 2)⁻¹ := by
            rw [inv_pow, mul_pow, hsqN]
          have h2 : (Real.sqrt N * r_tilde t)⁻¹ ^ 2 = (N * r_tilde t ^ 2)⁻¹ := by
            rw [inv_pow, mul_pow, hsqN]
          have h3 : (Real.sqrt N * r t)⁻¹ * (Real.sqrt N * r_tilde t)⁻¹ = (N * r t * r_tilde t)⁻¹ := by
            rw [← mul_inv]; congr 1
            calc Real.sqrt N * r t * (Real.sqrt N * r_tilde t)
                = (Real.sqrt N * Real.sqrt N) * r t * r_tilde t := by ring
              _ = N * r t * r_tilde t := by rw [hmulN]
          calc (lam * (Real.sqrt N * r t)⁻¹ - (Real.sqrt N * r_tilde t)⁻¹) ^ 2
              = lam ^ 2 * (Real.sqrt N * r t)⁻¹ ^ 2 -
                  2 * lam * ((Real.sqrt N * r t)⁻¹ * (Real.sqrt N * r_tilde t)⁻¹) +
                  (Real.sqrt N * r_tilde t)⁻¹ ^ 2 := by ring
            _ = lam ^ 2 * (N * r t ^ 2)⁻¹ - 2 * lam * (N * r t * r_tilde t)⁻¹ + (N * r_tilde t ^ 2)⁻¹ := by
                rw [h1, h2, h3]
        rw [hlin, intervalIntegral.integral_add ((hInt_r2.const_mul _).sub (hInt_rrt.const_mul _)) hInt_rt2,
          intervalIntegral.integral_sub (hInt_r2.const_mul _) (hInt_rrt.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hEq]
      exact intervalIntegral.integral_nonneg hs fun t _ => sq_nonneg _
    have hJ0_sq : J₀ ^ 2 ≤ I₀ * It₀ := by
      by_cases hI0 : I₀ = 0
      · have hle : ∀ lam : ℝ, 2 * lam * J₀ ≤ It₀ := fun lam => by
          have := hquad lam; rw [hI0, mul_zero, zero_sub] at this; linarith
        have hJ0_zero : J₀ = 0 := by
          by_contra hne
          have := hle ((It₀ + 1) / (2 * J₀))
          have hcancel : 2 * ((It₀ + 1) / (2 * J₀)) * J₀ = It₀ + 1 := by field_simp [hne]
          linarith
        rw [hJ0_zero, hI0]; norm_num
      · have hI0_pos : 0 < I₀ := lt_of_le_of_ne
          (intervalIntegral.integral_nonneg hs fun t _ => by positivity) (Ne.symm hI0)
        have := hquad (J₀ / I₀)
        have hrew : (J₀ / I₀) ^ 2 * I₀ - 2 * (J₀ / I₀) * J₀ + It₀ = It₀ - J₀ ^ 2 / I₀ := by
          field_simp [hI0_pos.ne']; ring
        rw [hrew] at this
        have hdiv : J₀ ^ 2 / I₀ ≤ It₀ := by linarith
        exact (div_le_iff₀ hI0_pos).mp hdiv |>.trans_eq (mul_comm It₀ I₀)
    have hJ0_nn : 0 ≤ J₀ := intervalIntegral.integral_nonneg hs fun t ht =>
      inv_nonneg.mpr (mul_nonneg (mul_nonneg hN.le (hr_pos t ht).le) (hrt_pos t ht).le)
    rw [← Real.sqrt_sq hJ0_nn]
    exact Real.sqrt_le_sqrt (hJ0_sq.trans (mul_le_mul hI hIt
      (intervalIntegral.integral_nonneg hs fun t _ => by positivity) hI_nn))
  rw [intervalIntegral.integral_add hInt_rrt hInt_rt2] at hpw
  exact hpw.trans (mul_le_mul_of_nonneg_left (add_le_add hCS hIt) (by positivity))

/-- Lemma `l:mixedpulse` (both pairs isolated): if both pairs satisfy `eq:onetau` with
`I ≤ C θ Q`, `Ĩ ≤ C θ̃ Q̃`, and `θ, θ̃ ≤ C_θ`, then choosing the better centre `t₀ ∈ {τ, τ̃}`
gives `∫ |t - t₀| k(t) dt ≤ C' * min(θ, θ̃)^{1/4}`. -/
theorem lemma_2_3_mixedpulse_both_isolated
    {C_0 C_θ Q Q_tilde I I_tilde θ θ_tilde M_τ M_τt : ℝ}
    (hC0 : 0 ≤ C_0) (hCθ : 1 ≤ C_θ) (hQ : 0 < Q) (hQt : 0 < Q_tilde)
    (hI0 : 0 ≤ I) (hIt0 : 0 ≤ I_tilde) (hθ0 : 0 ≤ θ) (hθt0 : 0 ≤ θ_tilde)
    (hI_le : I ≤ C_θ * θ * Q) (hIt_le : I_tilde ≤ C_θ * θ_tilde * Q_tilde)
    (hθ_le : θ ≤ C_θ) (hθt_le : θ_tilde ≤ C_θ)
    (hM1 : M_τ ≤ C_0 * (Real.sqrt (I * I_tilde) + I_tilde) / Q)
    (hM2 : M_τt ≤ C_0 * (Real.sqrt (I_tilde * I) + I) / Q_tilde) :
    min M_τ M_τt ≤ 2 * C_0 * C_θ ^ (2 : ℝ) * (min θ θ_tilde) ^ (1 / 4 : ℝ) := by
  -- Helper assuming `I ≤ I_tilde`
  have hsymm : ∀ {Qa Qb Ia Ib θa θb Ma Mb : ℝ},
      0 < Qa → 0 < Qb → 0 ≤ Ia → 0 ≤ Ib → 0 ≤ θa → 0 ≤ θb →
      Ia ≤ Ib → Ia ≤ C_θ * θa * Qa → Ib ≤ C_θ * θb * Qb →
      θa ≤ C_θ → θb ≤ C_θ →
      Ma ≤ C_0 * (Real.sqrt (Ia * Ib) + Ib) / Qa →
      Mb ≤ C_0 * (Real.sqrt (Ib * Ia) + Ia) / Qb →
      min Ma Mb ≤ 2 * C_0 * C_θ ^ (2 : ℝ) * (min θa θb) ^ (1 / 4 : ℝ) := by
    intro Qa Qb Ia Ib θa θb Ma Mb hQa hQb hIa hIb hθa hθb hIab hIa_le hIb_le hθa_le hθb_le hMa hMb
    have hsqrt_le_Ib : Real.sqrt (Ia * Ib) ≤ Ib := by
      nth_rw 2 [← Real.sqrt_sq hIb]
      exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_right hIab hIb)
    have hIa_le_sqrt : Ia ≤ Real.sqrt (Ib * Ia) := by
      nth_rw 1 [← Real.sqrt_sq hIa]
      exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_right hIab hIa)
    have hMa' : Ma ≤ 2 * C_0 * (Ib / Qa) := by
      have : C_0 * (Real.sqrt (Ia * Ib) + Ib) / Qa ≤ C_0 * (Ib + Ib) / Qa :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC0) hQa.le
      linarith [show C_0 * (Ib + Ib) / Qa = 2 * C_0 * (Ib / Qa) by ring]
    have hMb' : Mb ≤ 2 * C_0 * (Real.sqrt (Ia * Ib) / Qb) := by
      have hcomm : Ib * Ia = Ia * Ib := mul_comm Ib Ia
      have : C_0 * (Real.sqrt (Ib * Ia) + Ia) / Qb ≤ C_0 * (Real.sqrt (Ia * Ib) + Real.sqrt (Ia * Ib)) / Qb :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [← hcomm]; linarith) hC0) hQb.le
      linarith [show C_0 * (Real.sqrt (Ia * Ib) + Real.sqrt (Ia * Ib)) / Qb =
        2 * C_0 * (Real.sqrt (Ia * Ib) / Qb) by ring]
    have hmin_le : min Ma Mb ≤ 2 * C_0 * min (Ib / Qa) (Real.sqrt (Ia * Ib) / Qb) := by
      refine le_trans (min_le_min hMa' hMb') ?_
      rw [← mul_min_of_nonneg _ _ (by positivity)]
    have hthirds := min_le_rpow_thirds (div_nonneg hIb hQa.le) (div_nonneg (Real.sqrt_nonneg (Ia * Ib)) hQb.le)
    have hcomb : (Ib / Qa) ^ (1 / 3 : ℝ) * (Real.sqrt (Ia * Ib) / Qb) ^ (2 / 3 : ℝ) =
        (Ia / Qa) ^ (1 / 3 : ℝ) * (Ib / Qb) ^ (2 / 3 : ℝ) := by
      by_cases hIa0 : Ia = 0
      · simp [hIa0]
      · by_cases hIb0 : Ib = 0
        · simp [hIb0]
        · have hIa_p : 0 < Ia := lt_of_le_of_ne hIa (Ne.symm hIa0)
          have hIb_p : 0 < Ib := lt_of_le_of_ne hIb (Ne.symm hIb0)
          rw [Real.div_rpow hIb hQa.le, Real.div_rpow (Real.sqrt_nonneg _) hQb.le,
            Real.div_rpow hIa hQa.le, Real.div_rpow hIb hQb.le, Real.sqrt_eq_rpow,
            ← Real.rpow_mul (mul_nonneg hIa hIb), Real.mul_rpow hIa hIb]
          have h13 : (1 / 2 : ℝ) * (2 / 3) = 1 / 3 := by norm_num
          rw [h13]
          have hIb_add : Ib ^ (1 / 3 : ℝ) * Ib ^ (1 / 3 : ℝ) = Ib ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add hIb_p]; congr 1; norm_num
          calc Ib ^ (1 / 3 : ℝ) / Qa ^ (1 / 3 : ℝ) * (Ia ^ (1 / 3 : ℝ) * Ib ^ (1 / 3 : ℝ) / Qb ^ (2 / 3 : ℝ))
              = (Ia ^ (1 / 3 : ℝ) / Qa ^ (1 / 3 : ℝ)) * ((Ib ^ (1 / 3 : ℝ) * Ib ^ (1 / 3 : ℝ)) / Qb ^ (2 / 3 : ℝ)) := by ring
            _ = Ia ^ (1 / 3 : ℝ) / Qa ^ (1 / 3 : ℝ) * (Ib ^ (2 / 3 : ℝ) / Qb ^ (2 / 3 : ℝ)) := by rw [hIb_add]
    have hrat1 : Ia / Qa ≤ C_θ * θa := (div_le_iff₀ hQa).mpr (by linarith)
    have hrat2 : Ib / Qb ≤ C_θ * θb := (div_le_iff₀ hQb).mpr (by linarith)
    have hpow_le : (Ia / Qa) ^ (1 / 3 : ℝ) * (Ib / Qb) ^ (2 / 3 : ℝ) ≤
        C_θ * (θa ^ (1 / 3 : ℝ) * θb ^ (2 / 3 : ℝ)) := by
      have h1 : (Ia / Qa) ^ (1 / 3 : ℝ) ≤ (C_θ * θa) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (div_nonneg hIa hQa.le) hrat1 (by norm_num)
      have h2 : (Ib / Qb) ^ (2 / 3 : ℝ) ≤ (C_θ * θb) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (div_nonneg hIb hQb.le) hrat2 (by norm_num)
      have hmul := mul_le_mul h1 h2 (Real.rpow_nonneg (div_nonneg hIb hQb.le) _)
        (Real.rpow_nonneg (by positivity) _)
      rw [Real.mul_rpow (by linarith) hθa, Real.mul_rpow (by linarith) hθb] at hmul
      have hC_add : C_θ ^ (1 / 3 : ℝ) * C_θ ^ (2 / 3 : ℝ) = C_θ := by
        rw [← Real.rpow_add (by linarith : 0 < C_θ)]; norm_num
      linarith [show C_θ ^ (1 / 3 : ℝ) * θa ^ (1 / 3 : ℝ) * (C_θ ^ (2 / 3 : ℝ) * θb ^ (2 / 3 : ℝ)) =
        (C_θ ^ (1 / 3 : ℝ) * C_θ ^ (2 / 3 : ℝ)) * (θa ^ (1 / 3 : ℝ) * θb ^ (2 / 3 : ℝ)) by ring,
        show (C_θ ^ (1 / 3 : ℝ) * C_θ ^ (2 / 3 : ℝ)) * (θa ^ (1 / 3 : ℝ) * θb ^ (2 / 3 : ℝ)) =
          C_θ * (θa ^ (1 / 3 : ℝ) * θb ^ (2 / 3 : ℝ)) by rw [hC_add]]
    -- Bound `θa^{1/3} θb^{2/3} ≤ C_θ * min(θa, θb)^{1/4}`!
    have hθ_prod : θa ^ (1 / 3 : ℝ) * θb ^ (2 / 3 : ℝ) ≤ C_θ * (min θa θb) ^ (1 / 4 : ℝ) := by
      have hmin_nn : 0 ≤ min θa θb := le_min hθa hθb
      have hmin_le_C : min θa θb ≤ C_θ := (min_le_left _ _).trans hθa_le
      have hmin_div : min θa θb / C_θ ≤ 1 := (div_le_one (by linarith)).mpr hmin_le_C
      have h13_le_14 : (min θa θb) ^ (1 / 3 : ℝ) ≤ C_θ ^ (1 / 12 : ℝ) * (min θa θb) ^ (1 / 4 : ℝ) := by
        by_cases hm0 : min θa θb = 0
        · simp [hm0]
        · have hm_pos : 0 < min θa θb := lt_of_le_of_ne hmin_nn (Ne.symm hm0)
          have h := rpow_third_le_fourth (div_pos hm_pos (by linarith)) hmin_div
          rw [Real.div_rpow hmin_nn (by linarith), Real.div_rpow hmin_nn (by linarith),
            div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)] at h
          have hsub : C_θ ^ (1 / 3 : ℝ) = C_θ ^ (1 / 12 : ℝ) * C_θ ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add (by linarith : 0 < C_θ)]; congr 1; norm_num
          rw [hsub] at h
          exact le_of_mul_le_mul_right (by linarith : (min θa θb) ^ (1 / 3 : ℝ) * C_θ ^ (1 / 4 : ℝ) ≤
            (C_θ ^ (1 / 12 : ℝ) * (min θa θb) ^ (1 / 4 : ℝ)) * C_θ ^ (1 / 4 : ℝ))
            (Real.rpow_pos_of_pos (by linarith) _)
      have h13_bound : θa ^ (1 / 3 : ℝ) * θb ^ (2 / 3 : ℝ) ≤ C_θ ^ (2 / 3 : ℝ) * (min θa θb) ^ (1 / 3 : ℝ) := by
        rcases le_total θa θb with hab | hba
        · rw [min_eq_left hab, mul_comm (C_θ ^ (2 / 3 : ℝ))]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hθb hθb_le (by norm_num)) (Real.rpow_nonneg hθa _)
        · rw [min_eq_right hba]
          have h1 : θa ^ (1 / 3 : ℝ) ≤ C_θ ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hθa hθa_le (by norm_num)
          have h2 : θb ^ (2 / 3 : ℝ) = θb ^ (1 / 3 : ℝ) * θb ^ (1 / 3 : ℝ) := by
            by_cases hb0 : θb = 0
            · simp [hb0]
            · rw [← Real.rpow_add (lt_of_le_of_ne hθb (Ne.symm hb0))]; congr 1; norm_num
          have h3 : θb ^ (1 / 3 : ℝ) ≤ C_θ ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hθb hθb_le (by norm_num)
          rw [h2]
          calc θa ^ (1 / 3 : ℝ) * (θb ^ (1 / 3 : ℝ) * θb ^ (1 / 3 : ℝ))
              = (θa ^ (1 / 3 : ℝ) * θb ^ (1 / 3 : ℝ)) * θb ^ (1 / 3 : ℝ) := by ring
            _ ≤ (C_θ ^ (1 / 3 : ℝ) * C_θ ^ (1 / 3 : ℝ)) * θb ^ (1 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul h1 h3 (Real.rpow_nonneg hθb _) (Real.rpow_nonneg (by linarith) _))
                  (Real.rpow_nonneg hθb _)
            _ = C_θ ^ (2 / 3 : ℝ) * θb ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_add (by linarith : 0 < C_θ)]; congr 2; norm_num
      have hC_exp : C_θ ^ (2 / 3 : ℝ) * C_θ ^ (1 / 12 : ℝ) ≤ C_θ := by
        rw [← Real.rpow_add (by linarith : 0 < C_θ)]
        exact (Real.rpow_le_rpow_of_exponent_le hCθ (by norm_num : (2 / 3 : ℝ) + 1 / 12 ≤ 1)).trans_eq
          (Real.rpow_one C_θ)
      calc θa ^ (1 / 3 : ℝ) * θb ^ (2 / 3 : ℝ)
          ≤ C_θ ^ (2 / 3 : ℝ) * (min θa θb) ^ (1 / 3 : ℝ) := h13_bound
        _ ≤ C_θ ^ (2 / 3 : ℝ) * (C_θ ^ (1 / 12 : ℝ) * (min θa θb) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h13_le_14 (Real.rpow_nonneg (by linarith) _)
        _ = (C_θ ^ (2 / 3 : ℝ) * C_θ ^ (1 / 12 : ℝ)) * (min θa θb) ^ (1 / 4 : ℝ) := by ring
        _ ≤ C_θ * (min θa θb) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hC_exp (Real.rpow_nonneg hmin_nn _)
    have hC_sq : C_θ * C_θ = C_θ ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
    calc min Ma Mb
        ≤ 2 * C_0 * min (Ib / Qa) (Real.sqrt (Ia * Ib) / Qb) := hmin_le
      _ ≤ 2 * C_0 * ((Ia / Qa) ^ (1 / 3 : ℝ) * (Ib / Qb) ^ (2 / 3 : ℝ)) := by
          rw [← hcomb]; exact mul_le_mul_of_nonneg_left hthirds (by positivity)
      _ ≤ 2 * C_0 * (C_θ * (θa ^ (1 / 3 : ℝ) * θb ^ (2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ 2 * C_0 * (C_θ * (C_θ * (min θa θb) ^ (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_prod (by linarith)) (by positivity)
      _ = 2 * C_0 * C_θ ^ (2 : ℝ) * (min θa θb) ^ (1 / 4 : ℝ) := by rw [← hC_sq]; ring
  rcases le_total I I_tilde with hle | hge
  · exact hsymm hQ hQt hI0 hIt0 hθ0 hθt0 hle hI_le hIt_le hθ_le hθt_le hM1 hM2
  · rw [min_comm M_τ M_τt, min_comm θ θ_tilde]
    exact hsymm hQt hQ hIt0 hI0 hθt0 hθ0 hge hIt_le hI_le hθt_le hθ_le hM2 hM1

/-! ### Part 3: Lemma `l:hardpredict` (Kepler comparison) -/

/-- A two-body repulsive Kepler solution `z'' = (2 / N) K(z)` on `[0, T]` in integral form. -/
structure KeplerSolution where
  T : ℝ
  hT : 0 ≤ T
  N : ℝ
  hN : 0 < N
  z : ℝ → R3
  v : ℝ → R3
  hz_cont : ContinuousOn z (Icc 0 T)
  hv_cont : ContinuousOn v (Icc 0 T)
  hz_pos : ∀ t ∈ Icc 0 T, 0 < ‖z t‖
  hz_int : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, z b - z a = ∫ t in a..b, v t
  hv_int : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, v b - v a = ∫ t in a..b, (2 / N) • coulombK (z t)

namespace KeplerSolution

/-- Conserved Kepler energy `H_z(t) = ‖z'(t)‖² / 2 + 2 / (N ‖z(t)‖)`. -/
noncomputable def energy (K : KeplerSolution) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖K.v t‖ ^ 2 + 2 / (K.N * ‖K.z t‖)

lemma coulombK_z_cont (K : KeplerSolution) :
    ContinuousOn (fun t => coulombK (K.z t)) (Icc 0 K.T) := by
  unfold coulombK
  refine ContinuousOn.smul (M := ℝ) ?_ K.hz_cont
  refine ContinuousOn.inv₀ (K.hz_cont.norm.pow 3) ?_
  intro t ht; exact pow_ne_zero 3 (K.hz_pos t ht).ne'

/-- Conservation of Kepler energy `H_z(b) = H_z(a)` for all `a, b ∈ [0, T]`. -/
theorem energy_const (K : KeplerSolution) {a b : ℝ} (ha : a ∈ Icc 0 K.T) (hb : b ∈ Icc 0 K.T) :
    K.energy b = K.energy a := by
  have haux : ∀ {c d : ℝ}, c ≤ d → c ∈ Icc 0 K.T → d ∈ Icc 0 K.T → K.energy d = K.energy c := by
    intro c d hcd hc hd
    have hsub : Icc c d ⊆ Icc 0 K.T := Icc_subset_Icc hc.1 hd.2
    have hK_int : IntervalIntegrable (fun t => (2 / K.N) • coulombK (K.z t)) volume c d := by
      have : ContinuousOn (fun t => (2 / K.N) • coulombK (K.z t)) (uIcc c d) := by
        rw [uIcc_of_le hcd]; exact ContinuousOn.smul (M := ℝ) continuousOn_const (K.coulombK_z_cont.mono hsub)
      exact this.intervalIntegrable
    have h1 := half_norm_sq_sub_of_integral hcd hK_int (fun t ht => K.hv_int c hc t (hsub ht))
    have h2 := inv_norm_sub_of_integral hcd (K.hz_cont.mono hsub) (K.hv_cont.mono hsub)
      (fun t ht => K.hz_pos t (hsub ht)) (fun t ht => K.hz_int c hc t (hsub ht))
    have h2' : 2 / (K.N * ‖K.z d‖) - 2 / (K.N * ‖K.z c‖) =
        ∫ t in c..d, (2 / K.N) * (-inner ℝ (K.v t) (coulombK (K.z t))) := by
      rw [intervalIntegral.integral_const_mul, ← h2]; ring
    have hsum : K.energy d - K.energy c = 0 := by
      unfold energy
      have hrew : ((1 / 2 : ℝ) * ‖K.v d‖ ^ 2 + 2 / (K.N * ‖K.z d‖)) -
          ((1 / 2 : ℝ) * ‖K.v c‖ ^ 2 + 2 / (K.N * ‖K.z c‖)) =
          ((1 / 2 : ℝ) * ‖K.v d‖ ^ 2 - (1 / 2 : ℝ) * ‖K.v c‖ ^ 2) +
          (2 / (K.N * ‖K.z d‖) - 2 / (K.N * ‖K.z c‖)) := by ring
      rw [hrew, h1, h2']
      have hInt1 : IntervalIntegrable (fun t => inner ℝ (K.v t) ((2 / K.N) • coulombK (K.z t))) volume c d := by
        have : ContinuousOn (fun t => inner ℝ (K.v t) ((2 / K.N) • coulombK (K.z t))) (uIcc c d) := by
          rw [uIcc_of_le hcd]
          exact continuousOn_inner_r3 (K.hv_cont.mono hsub)
            (ContinuousOn.smul (M := ℝ) continuousOn_const (K.coulombK_z_cont.mono hsub))
        exact this.intervalIntegrable
      have hInt2 : IntervalIntegrable (fun t => (2 / K.N) * (-inner ℝ (K.v t) (coulombK (K.z t)))) volume c d := by
        have : ContinuousOn (fun t => (2 / K.N) * (-inner ℝ (K.v t) (coulombK (K.z t)))) (uIcc c d) := by
          rw [uIcc_of_le hcd]
          exact continuousOn_const.mul (continuousOn_inner_r3 (K.hv_cont.mono hsub) (K.coulombK_z_cont.mono hsub)).neg
        exact this.intervalIntegrable
      rw [← intervalIntegral.integral_add hInt1 hInt2]
      convert intervalIntegral.integral_zero (a := c) (b := d) (μ := volume) using 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [real_inner_smul_right]; ring
    linarith
  rcases le_total a b with hab | hba
  · exact haux hab ha hb
  · exact (haux hba hb ha).symm

/-- Velocity bound from conserved Kepler energy: `‖z'(t)‖ ≤ √(2 H_z(t₁))`. -/
lemma norm_v_le_sqrt_energy (K : KeplerSolution) {t₁ t : ℝ}
    (ht₁ : t₁ ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T) :
    ‖K.v t‖ ≤ Real.sqrt (2 * K.energy t₁) := by
  have heq := K.energy_const ht₁ ht
  have hpot : 0 ≤ 2 / (K.N * ‖K.z t‖) := div_nonneg (by norm_num) (mul_pos K.hN (K.hz_pos t ht)).le
  have hsq : ‖K.v t‖ ^ 2 ≤ 2 * K.energy t₁ := by unfold energy at heq ⊢; linarith
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- First bound of `(eq:hardimp)` in Lemma `l:hardpredict`:
Integrating `(‖z‖)'' ≥ 2 / (N ‖z‖²)` gives `∫_0^T (N ‖z(u)‖²)⁻¹ du ≤ √(2 H_z(t₁))`. -/
theorem total_impulse_le (K : KeplerSolution) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc 0 K.T) :
    ∫ u in (0 : ℝ)..K.T, (K.N * ‖K.z u‖ ^ 2)⁻¹ ≤ Real.sqrt (2 * K.energy t₁) := by
  -- Use `unit_vec_sub_of_integral`: `n(t) = ‖z(t)‖⁻¹ • z(t)` satisfies
  -- `⟨n(T), v(T)⟩ - ⟨n(0), v(0)⟩ = ∫_0^T (⟨n', v⟩ + ⟨n, (2/N) K(z)⟩) ≥ ∫_0^T 2 / (N ‖z‖²)`.
  let n : ℝ → R3 := fun t => ‖K.z t‖⁻¹ • K.z t
  let n' : ℝ → R3 := fun t =>
    ‖K.z t‖⁻¹ • (K.v t - inner ℝ (K.v t) (n t) • n t)
  have hn_int : ∀ t ∈ Icc 0 K.T, n t - n 0 = ∫ s in (0 : ℝ)..t, n' s := by
    intro t ht
    exact unit_vec_sub_of_integral ht.1
      (K.hz_cont.mono (Icc_subset_Icc le_rfl ht.2))
      (K.hv_cont.mono (Icc_subset_Icc le_rfl ht.2))
      (fun u hu => K.hz_pos u (Icc_subset_Icc le_rfl ht.2 hu))
      (fun u hu => K.hz_int 0 (left_mem_Icc.mpr K.hT) u (Icc_subset_Icc le_rfl ht.2 hu))
  have hn_cont : ContinuousOn n (Icc 0 K.T) :=
    ContinuousOn.smul (M := ℝ) (K.hz_cont.norm.inv₀ fun t ht => (K.hz_pos t ht).ne') K.hz_cont
  have hn'_cont : ContinuousOn n' (Icc 0 K.T) :=
    ContinuousOn.smul (M := ℝ) (K.hz_cont.norm.inv₀ fun t ht => (K.hz_pos t ht).ne')
      (K.hv_cont.sub (ContinuousOn.smul (M := ℝ) (continuousOn_inner_r3 K.hv_cont hn_cont) hn_cont))
  have hv'_cont : ContinuousOn (fun t => (2 / K.N) • coulombK (K.z t)) (Icc 0 K.T) :=
    ContinuousOn.smul (M := ℝ) continuousOn_const K.coulombK_z_cont
  have hibp := inner_sub_inner_of_integral K.hT
    (by rw [← uIcc_of_le K.hT] at hn'_cont; exact hn'_cont.intervalIntegrable)
    (by rw [← uIcc_of_le K.hT] at hv'_cont; exact hv'_cont.intervalIntegrable)
    hn_int (fun t ht => K.hv_int 0 (left_mem_Icc.mpr K.hT) t ht)
  have hInt_lhs : IntervalIntegrable (fun u => 2 * (K.N * ‖K.z u‖ ^ 2)⁻¹) volume 0 K.T := by
    have : ContinuousOn (fun u => 2 * (K.N * ‖K.z u‖ ^ 2)⁻¹) (uIcc 0 K.T) := by
      rw [uIcc_of_le K.hT]
      exact continuousOn_const.mul (ContinuousOn.inv₀
        (continuousOn_const.mul (K.hz_cont.norm.pow 2))
        fun u hu => (mul_pos K.hN (pow_pos (K.hz_pos u hu) 2)).ne')
    exact this.intervalIntegrable
  have hInt_rhs : IntervalIntegrable
      (fun t => inner ℝ (n' t) (K.v t) + inner ℝ (n t) ((2 / K.N) • coulombK (K.z t))) volume 0 K.T := by
    have : ContinuousOn (fun t => inner ℝ (n' t) (K.v t) + inner ℝ (n t) ((2 / K.N) • coulombK (K.z t)))
        (uIcc 0 K.T) := by
      rw [uIcc_of_le K.hT]
      exact (continuousOn_inner_r3 hn'_cont K.hv_cont).add (continuousOn_inner_r3 hn_cont hv'_cont)
    exact this.intervalIntegrable
  have hn_norm : ∀ t ∈ Icc 0 K.T, ‖n t‖ = 1 := fun t ht => by
    simp only [n, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (K.hz_pos t ht))]
    exact inv_mul_cancel₀ (K.hz_pos t ht).ne'
  have hmono : ∫ u in (0 : ℝ)..K.T, 2 * (K.N * ‖K.z u‖ ^ 2)⁻¹ ≤
      inner ℝ (n K.T) (K.v K.T) - inner ℝ (n 0) (K.v 0) := by
    rw [hibp]
    refine intervalIntegral.integral_mono_on K.hT hInt_lhs hInt_rhs fun t ht => ?_
    have hzp : 0 < ‖K.z t‖ := K.hz_pos t ht
    have h1 : 0 ≤ inner ℝ (n' t) (K.v t) := by
      simp only [n', real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
      have hcs : (inner ℝ (K.v t) (n t)) ^ 2 ≤ ‖K.v t‖ ^ 2 := by
        have h := abs_real_inner_le_norm (K.v t) (n t)
        rw [hn_norm t ht, mul_one] at h
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [real_inner_comm (K.v t) (n t)]
      exact mul_nonneg (inv_nonneg.mpr hzp.le) (by nlinarith)
    have h2 : inner ℝ (n t) ((2 / K.N) • coulombK (K.z t)) = 2 * (K.N * ‖K.z t‖ ^ 2)⁻¹ := by
      simp only [n, real_inner_smul_left, real_inner_smul_right, inner_coulombK_self]
      field_simp [K.hN.ne', hzp.ne']
    linarith
  have hbdT : inner ℝ (n K.T) (K.v K.T) ≤ Real.sqrt (2 * K.energy t₁) := by
    calc inner ℝ (n K.T) (K.v K.T) ≤ |inner ℝ (n K.T) (K.v K.T)| := le_abs_self _
      _ ≤ ‖n K.T‖ * ‖K.v K.T‖ := abs_real_inner_le_norm _ _
      _ = ‖K.v K.T‖ := by rw [hn_norm K.T (right_mem_Icc.mpr K.hT), one_mul]
      _ ≤ Real.sqrt (2 * K.energy t₁) := K.norm_v_le_sqrt_energy ht₁ (right_mem_Icc.mpr K.hT)
  have hbd0 : -inner ℝ (n 0) (K.v 0) ≤ Real.sqrt (2 * K.energy t₁) := by
    calc -inner ℝ (n 0) (K.v 0) ≤ |inner ℝ (n 0) (K.v 0)| := neg_le_abs _
      _ ≤ ‖n 0‖ * ‖K.v 0‖ := abs_real_inner_le_norm _ _
      _ = ‖K.v 0‖ := by rw [hn_norm 0 (left_mem_Icc.mpr K.hT), one_mul]
      _ ≤ Real.sqrt (2 * K.energy t₁) := K.norm_v_le_sqrt_energy ht₁ (left_mem_Icc.mpr K.hT)
  rw [intervalIntegral.integral_const_mul] at hmono
  linarith

/-- Virial growth along a Kepler solution: `(z · z')' ≥ H_z(t₁)`, so for `a ≤ b` in `[0, T]`,
`inner ℝ (z b) (v b) - inner ℝ (z a) (v a) ≥ (b - a) * H_z(t₁)`. -/
theorem virial_ge_energy (K : KeplerSolution) {t₁ a b : ℝ} (hab : a ≤ b)
    (ht₁ : t₁ ∈ Icc 0 K.T) (ha : a ∈ Icc 0 K.T) (hb : b ∈ Icc 0 K.T) :
    (b - a) * K.energy t₁ ≤ inner ℝ (K.z b) (K.v b) - inner ℝ (K.z a) (K.v a) := by
  have hsub : Icc a b ⊆ Icc 0 K.T := Icc_subset_Icc ha.1 hb.2
  have hv_int : IntervalIntegrable K.v volume a b := by
    have : ContinuousOn K.v (uIcc a b) := by rw [uIcc_of_le hab]; exact K.hv_cont.mono hsub
    exact this.intervalIntegrable
  have hK_int : IntervalIntegrable (fun t => (2 / K.N) • coulombK (K.z t)) volume a b := by
    have : ContinuousOn (fun t => (2 / K.N) • coulombK (K.z t)) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact ContinuousOn.smul (M := ℝ) continuousOn_const (K.coulombK_z_cont.mono hsub)
    exact this.intervalIntegrable
  rw [inner_sub_inner_of_integral hab hv_int hK_int
    (fun t ht => K.hz_int a ha t (hsub ht)) (fun t ht => K.hv_int a ha t (hsub ht))]
  have hInt_rhs : IntervalIntegrable
      (fun t => inner ℝ (K.v t) (K.v t) + inner ℝ (K.z t) ((2 / K.N) • coulombK (K.z t))) volume a b := by
    have : ContinuousOn (fun t => inner ℝ (K.v t) (K.v t) +
        inner ℝ (K.z t) ((2 / K.N) • coulombK (K.z t))) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact (continuousOn_inner_r3 (K.hv_cont.mono hsub) (K.hv_cont.mono hsub)).add
        (continuousOn_inner_r3 (K.hz_cont.mono hsub)
          (ContinuousOn.smul (M := ℝ) continuousOn_const (K.coulombK_z_cont.mono hsub)))
    exact this.intervalIntegrable
  have hmono : ∫ _ in a..b, K.energy t₁ ≤
      ∫ t in a..b, (inner ℝ (K.v t) (K.v t) + inner ℝ (K.z t) ((2 / K.N) • coulombK (K.z t))) := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hInt_rhs fun t ht => ?_
    rw [← K.energy_const ht₁ (hsub ht), real_inner_self_eq_norm_sq, real_inner_smul_right,
      inner_coulombK_self]
    unfold energy
    have h1 : 2 / K.N * ‖K.z t‖⁻¹ = 2 / (K.N * ‖K.z t‖) := by ring
    have h2 : 0 ≤ (1 / 2 : ℝ) * ‖K.v t‖ ^ 2 := by positivity
    linarith
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono

/-- Side velocity and tail force estimates (`eq:keplerside`) of Lemma `l:hardpredict`:
If `H_z(t₁) ≥ c₁ Q²`, `‖z'(t)‖ ≤ C₁ Q`, `‖z(t₁)‖ ≤ C₂ p`, and `C₂ p ≤ (c₁ / (4 C₁)) H Q`,
then for every `u ∈ [0, T]` with `u - t₁ ≥ H`, we have `‖z(u)‖ ≥ (c₁ / (2 C₁)) Q (u - t₁)`,
`‖z'(u)‖ ≥ (c₁ / (4 C₁)) Q`, and `∫_{t₁ + H}^T (N ‖z(u)‖²)⁻¹ du ≤ (2 C₁ / c₁)² / (N Q² H)`. -/
theorem lemma_2_3_hardpredict_side_right (K : KeplerSolution)
    {t₁ H Q p c₁ C₁ C₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 K.T) (hH : 0 < H) (hQ : 0 < Q) (hp : 0 < p)
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hcC : c₁ ≤ 4 * C₁ ^ 2)
    (hEn : c₁ * Q ^ 2 ≤ K.energy t₁)
    (hv_hi : ∀ t ∈ Icc 0 K.T, ‖K.v t‖ ≤ C₁ * Q)
    (hz_init : ‖K.z t₁‖ ≤ C₂ * p)
    (hp_small : C₂ * p ≤ (c₁ / (4 * C₁)) * H * Q)
    (ht₁H : t₁ + H ≤ K.T) :
    (∀ u ∈ Icc (t₁ + H) K.T,
      (c₁ / (2 * C₁)) * Q * (u - t₁) ≤ ‖K.z u‖ ∧
      (c₁ / (4 * C₁)) * Q ≤ ‖K.v u‖) ∧
    ∫ u in (t₁ + H)..K.T, (K.N * ‖K.z u‖ ^ 2)⁻¹ ≤ (2 * C₁ / c₁) ^ 2 / (K.N * Q ^ 2 * H) := by
  have hpoint : ∀ u ∈ Icc (t₁ + H) K.T,
      (c₁ / (2 * C₁)) * Q * (u - t₁) ≤ ‖K.z u‖ ∧
      (c₁ / (4 * C₁)) * Q ≤ ‖K.v u‖ := by
    intro u hu
    have hu_mem : u ∈ Icc 0 K.T := ⟨by linarith [ht₁.1, hu.1], hu.2⟩
    have hd : H ≤ u - t₁ := by linarith [hu.1]
    have hd_pos : 0 < u - t₁ := lt_of_lt_of_le hH hd
    have hvir := K.virial_ge_energy (by linarith : t₁ ≤ u) ht₁ ht₁ hu_mem
    have hinit : |inner ℝ (K.z t₁) (K.v t₁)| ≤ C₂ * p * (C₁ * Q) := by
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hz_init (hv_hi t₁ ht₁) (norm_nonneg _) (by positivity))
    have hinit_small : C₂ * p * (C₁ * Q) ≤ (1 / 4 : ℝ) * c₁ * Q ^ 2 * (u - t₁) := by
      have h1 : C₂ * p * (C₁ * Q) ≤ ((c₁ / (4 * C₁)) * H * Q) * (C₁ * Q) :=
        mul_le_mul_of_nonneg_right hp_small (by positivity)
      have h2 : ((c₁ / (4 * C₁)) * H * Q) * (C₁ * Q) = (1 / 4 : ℝ) * c₁ * Q ^ 2 * H := by
        field_simp [hC₁.ne']
      have h3 : (1 / 4 : ℝ) * c₁ * Q ^ 2 * H ≤ (1 / 4 : ℝ) * c₁ * Q ^ 2 * (u - t₁) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      linarith
    have hprod_ge : (1 / 2 : ℝ) * c₁ * Q ^ 2 * (u - t₁) ≤ ‖K.z u‖ * ‖K.v u‖ := by
      have h1 : inner ℝ (K.z u) (K.v u) ≤ ‖K.z u‖ * ‖K.v u‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have h2 : c₁ * Q ^ 2 * (u - t₁) ≤ (u - t₁) * K.energy t₁ := by
        calc c₁ * Q ^ 2 * (u - t₁) = (u - t₁) * (c₁ * Q ^ 2) := by ring
          _ ≤ (u - t₁) * K.energy t₁ := mul_le_mul_of_nonneg_left hEn hd_pos.le
      have h3 : inner ℝ (K.z t₁) (K.v t₁) ≥ -(C₂ * p * (C₁ * Q)) := by linarith [neg_abs_le (inner ℝ (K.z t₁) (K.v t₁))]
      have h4 : 0 ≤ c₁ * Q ^ 2 * (u - t₁) := by positivity
      linarith [show 1 / 4 * c₁ * Q ^ 2 * (u - t₁) = (1 / 4) * (c₁ * Q ^ 2 * (u - t₁)) by ring,
        show 1 / 2 * c₁ * Q ^ 2 * (u - t₁) = (1 / 2) * (c₁ * Q ^ 2 * (u - t₁)) by ring]
    -- Upper bound on `‖z u‖ ≤ C₂ p + C₁ Q (u - t₁) ≤ 2 C₁ Q (u - t₁)`
    have hz_hi : ‖K.z u‖ ≤ 2 * C₁ * Q * (u - t₁) := by
      have hsub_eq := K.hz_int t₁ ht₁ u hu_mem
      have htri : ‖K.z u‖ ≤ ‖K.z t₁‖ + ‖K.z u - K.z t₁‖ := by
        calc ‖K.z u‖ = ‖K.z t₁ + (K.z u - K.z t₁)‖ := by abel_nf
          _ ≤ ‖K.z t₁‖ + ‖K.z u - K.z t₁‖ := norm_add_le _ _
      have hint_v : ‖∫ t in t₁..u, K.v t‖ ≤ C₁ * Q * (u - t₁) := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C₁ * Q)
          (f := K.v) (a := t₁) (b := u) (fun t ht => by
            rw [uIoc_of_le (by linarith : t₁ ≤ u)] at ht
            exact hv_hi t ⟨by linarith [ht₁.1, ht.1], by linarith [hu.2, ht.2]⟩)
        simpa [abs_of_pos hd_pos, mul_comm] using h1
      have hC_rel : c₁ / (4 * C₁) ≤ C₁ := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      have hp_le : C₂ * p ≤ C₁ * Q * (u - t₁) := by
        calc C₂ * p ≤ (c₁ / (4 * C₁)) * H * Q := hp_small
          _ ≤ C₁ * H * Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_rel hH.le) hQ.le
          _ = C₁ * Q * H := by ring
          _ ≤ C₁ * Q * (u - t₁) := mul_le_mul_of_nonneg_left hd (by positivity)
      rw [hsub_eq] at htri
      linarith
    constructor
    · have hv_u := hv_hi u hu_mem
      have h1 : (1 / 2 : ℝ) * c₁ * Q ^ 2 * (u - t₁) ≤ ‖K.z u‖ * (C₁ * Q) :=
        hprod_ge.trans (mul_le_mul_of_nonneg_left hv_u (norm_nonneg _))
      have h2 : (c₁ / (2 * C₁)) * Q * (u - t₁) * (C₁ * Q) = (1 / 2 : ℝ) * c₁ * Q ^ 2 * (u - t₁) := by
        field_simp [hC₁.ne']
      exact le_of_mul_le_mul_right (by linarith) (mul_pos hC₁ hQ)
    · have h1 : (1 / 2 : ℝ) * c₁ * Q ^ 2 * (u - t₁) ≤ (2 * C₁ * Q * (u - t₁)) * ‖K.v u‖ :=
        hprod_ge.trans (mul_le_mul_of_nonneg_right hz_hi (norm_nonneg _))
      have h2 : (2 * C₁ * Q * (u - t₁)) * ((c₁ / (4 * C₁)) * Q) = (1 / 2 : ℝ) * c₁ * Q ^ 2 * (u - t₁) := by
        field_simp [hC₁.ne']; ring
      exact le_of_mul_le_mul_left (by linarith) (show 0 < 2 * C₁ * Q * (u - t₁) by positivity)
  refine ⟨hpoint, ?_⟩
  have hKN := K.hN
  -- Tail integral bound `∫_{t₁ + H}^T (N ‖z u‖²)^{-1} ≤ (2 C₁ / c₁)² / (N Q² H)`
  have hsub : Icc (t₁ + H) K.T ⊆ Icc 0 K.T := Icc_subset_Icc (by linarith [ht₁.1]) le_rfl
  have hInt1 : IntervalIntegrable (fun u => (K.N * ‖K.z u‖ ^ 2)⁻¹) volume (t₁ + H) K.T := by
    have : ContinuousOn (fun u => (K.N * ‖K.z u‖ ^ 2)⁻¹) (uIcc (t₁ + H) K.T) := by
      rw [uIcc_of_le ht₁H]
      exact ContinuousOn.inv₀ (continuousOn_const.mul ((K.hz_cont.mono hsub).norm.pow 2))
        fun u hu => (mul_pos K.hN (pow_pos (K.hz_pos u (hsub hu)) 2)).ne'
    exact this.intervalIntegrable
  have hInt2 : IntervalIntegrable
      (fun u => (2 * C₁ / c₁) ^ 2 / (K.N * Q ^ 2) * (u - t₁)⁻¹ ^ 2) volume (t₁ + H) K.T := by
    have : ContinuousOn (fun u => (2 * C₁ / c₁) ^ 2 / (K.N * Q ^ 2) * (u - t₁)⁻¹ ^ 2) (uIcc (t₁ + H) K.T) := by
      rw [uIcc_of_le ht₁H]
      exact continuousOn_const.mul ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
        fun u hu => (by linarith [hu.1] : 0 < u - t₁).ne').pow 2)
    exact this.intervalIntegrable
  have hmono : ∫ u in (t₁ + H)..K.T, (K.N * ‖K.z u‖ ^ 2)⁻¹ ≤
      ∫ u in (t₁ + H)..K.T, (2 * C₁ / c₁) ^ 2 / (K.N * Q ^ 2) * (u - t₁)⁻¹ ^ 2 := by
    refine intervalIntegral.integral_mono_on ht₁H hInt1 hInt2 fun u hu => ?_
    have hz_lo := (hpoint u hu).1
    have hd_pos : 0 < u - t₁ := by linarith [hu.1]
    have hsq : ((c₁ / (2 * C₁)) * Q * (u - t₁)) ^ 2 ≤ ‖K.z u‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hz_lo 2
    have hinv : (K.N * ‖K.z u‖ ^ 2)⁻¹ ≤ (K.N * ((c₁ / (2 * C₁)) * Q * (u - t₁)) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsq K.hN.le)
    convert hinv using 1
    field_simp [K.hN.ne', hQ.ne', hc₁.ne', hC₁.ne', hd_pos.ne']
  rw [intervalIntegral.integral_const_mul] at hmono
  have hint_inv2 : ∫ u in (t₁ + H)..K.T, (u - t₁)⁻¹ ^ 2 ≤ H⁻¹ := by
    have hderiv : ∀ u ∈ Ioo (t₁ + H) K.T, HasDerivAt (fun x => -(x - t₁)⁻¹) ((u - t₁)⁻¹ ^ 2) u := by
      intro u hu
      have hd : 0 < u - t₁ := by linarith [hu.1]
      have h1 : HasDerivAt (fun x => (x - t₁)⁻¹) (-1 / (u - t₁) ^ 2) u :=
        ((hasDerivAt_id u).sub_const t₁).inv hd.ne'
      convert h1.neg using 1
      field_simp [hd.ne']
    have hcont : ContinuousOn (fun x => -(x - t₁)⁻¹) (Icc (t₁ + H) K.T) :=
      (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
        fun x hx => (by linarith [hx.1] : 0 < x - t₁).ne').neg
    have hint : IntervalIntegrable (fun u => (u - t₁)⁻¹ ^ 2) volume (t₁ + H) K.T := by
      have : ContinuousOn (fun u => (u - t₁)⁻¹ ^ 2) (uIcc (t₁ + H) K.T) := by
        rw [uIcc_of_le ht₁H]
        exact (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
          fun x hx => (by linarith [hx.1] : 0 < x - t₁).ne').pow 2
      exact this.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁H hcont hderiv hint]
    have hT_nn : 0 ≤ (K.T - t₁)⁻¹ := inv_nonneg.mpr (by linarith)
    have hH_eq : (t₁ + H - t₁)⁻¹ = H⁻¹ := by ring_nf
    linarith
  have hbound : (2 * C₁ / c₁) ^ 2 / (K.N * Q ^ 2) * ∫ u in (t₁ + H)..K.T, (u - t₁)⁻¹ ^ 2 ≤
      (2 * C₁ / c₁) ^ 2 / (K.N * Q ^ 2) * H⁻¹ :=
    mul_le_mul_of_nonneg_left hint_inv2 (by positivity)
  have heq : (2 * C₁ / c₁) ^ 2 / (K.N * Q ^ 2) * H⁻¹ = (2 * C₁ / c₁) ^ 2 / (K.N * Q ^ 2 * H) := by
    field_simp [K.hN.ne', hQ.ne', hH.ne', hc₁.ne']
  linarith

/-- Time reversal preserves the repulsive Kepler equation on the same interval. -/
noncomputable def reverse (K : KeplerSolution) : KeplerSolution := by
  have hmap : MapsTo (fun t : ℝ => K.T - t) (Icc 0 K.T) (Icc 0 K.T) := by
    rintro t ⟨ht0, htT⟩
    exact ⟨sub_nonneg.mpr htT, sub_le_self _ ht0⟩
  refine
    { T := K.T
      hT := K.hT
      N := K.N
      hN := K.hN
      z := fun t => K.z (K.T - t)
      v := fun t => -K.v (K.T - t)
      hz_cont := K.hz_cont.comp (continuous_const.sub continuous_id).continuousOn hmap
      hv_cont := (K.hv_cont.comp (continuous_const.sub continuous_id).continuousOn hmap).neg
      hz_pos := fun t ht => K.hz_pos _ (hmap ht)
      hz_int := ?_
      hv_int := ?_ }
  · intro a ha b hb
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left,
      ← K.hz_int (K.T - b) (hmap hb) (K.T - a) (hmap ha)]
    abel
  · intro a ha b hb
    rw [intervalIntegral.integral_comp_sub_left (fun t => (2 / K.N) • coulombK (K.z t)) K.T,
      ← K.hv_int (K.T - b) (hmap hb) (K.T - a) (hmap ha)]
    abel

/-- The left side of the Kepler comparison in `eq:keplerside`, obtained by reversing time. -/
theorem lemma_2_3_hardpredict_side_left (K : KeplerSolution)
    {t₁ H Q p c₁ C₁ C₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 K.T) (hH : 0 < H) (hQ : 0 < Q) (hp : 0 < p)
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hcC : c₁ ≤ 4 * C₁ ^ 2)
    (hEn : c₁ * Q ^ 2 ≤ K.energy t₁)
    (hv_hi : ∀ t ∈ Icc 0 K.T, ‖K.v t‖ ≤ C₁ * Q)
    (hz_init : ‖K.z t₁‖ ≤ C₂ * p)
    (hp_small : C₂ * p ≤ (c₁ / (4 * C₁)) * H * Q)
    (ht₁H : H ≤ t₁) :
    (∀ u ∈ Icc 0 (t₁ - H),
      (c₁ / (2 * C₁)) * Q * (t₁ - u) ≤ ‖K.z u‖ ∧
      (c₁ / (4 * C₁)) * Q ≤ ‖K.v u‖) ∧
    ∫ u in (0 : ℝ)..(t₁ - H), (K.N * ‖K.z u‖ ^ 2)⁻¹ ≤ (2 * C₁ / c₁) ^ 2 / (K.N * Q ^ 2 * H) := by
  have hreflect (t : ℝ) : K.T - (K.T - t) = t := by ring
  have hmap (t : ℝ) (ht : t ∈ Icc 0 K.T) : K.T - t ∈ Icc 0 K.T :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have henergy : K.reverse.energy (K.T - t₁) = K.energy t₁ := by
    simp [energy, reverse, hreflect]
  have hvel (t : ℝ) (ht : t ∈ Icc 0 K.reverse.T) : ‖K.reverse.v t‖ ≤ C₁ * Q := by
    simpa [reverse] using hv_hi (K.T - t) (hmap t ht)
  have hinit : ‖K.reverse.z (K.T - t₁)‖ ≤ C₂ * p := by
    simpa [reverse, hreflect] using hz_init
  obtain ⟨hpoint, htail⟩ := lemma_2_3_hardpredict_side_right K.reverse (hmap t₁ ht₁)
    hH hQ hp hc₁ hC₁ hC₂ hcC (henergy ▸ hEn) hvel hinit hp_small
    (by change K.T - t₁ + H ≤ K.T; linarith)
  constructor
  · intro u hu
    have hu' : K.T - u ∈ Icc (K.T - t₁ + H) K.reverse.T :=
      ⟨by linarith [hu.2], sub_le_self _ hu.1⟩
    have hdist : K.T - u - (K.T - t₁) = t₁ - u := by ring
    simpa [reverse, hreflect, hdist] using hpoint (K.T - u) hu'
  · change (∫ u in (K.T - t₁ + H)..K.T, (K.N * ‖K.z (K.T - u)‖ ^ 2)⁻¹) ≤ _ at htail
    rw [intervalIntegral.integral_comp_sub_left (fun t => (K.N * ‖K.z t‖ ^ 2)⁻¹) K.T, sub_self,
      show K.T - (K.T - t₁ + H) = t₁ - H by ring] at htail
    exact htail

end KeplerSolution

/-- Step 2 of Lemma `l:hardpredict` (core comparison on `[a, b]` with `x(a) = 0` and `v(a) = 0`):
Applying `first_moment_estimate_forward` from `Section1.FirstMoment` bounds the Coulomb force
difference `∫_a^b ‖F(u)‖ du` directly by `C_M exp(C_M) E₀`! -/
theorem lemma_2_3_hardpredict_core_forward
    {a b C_M E₀ : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) (hCM : 0 ≤ C_M) (hE₀ : 0 ≤ E₀)
    {x v g F : ℝ → R3} {b_wt : ℝ → ℝ}
    (hv_int : IntervalIntegrable v volume a b)
    (hF_int : IntervalIntegrable F volume a b)
    (hb_int : IntervalIntegrable b_wt volume a b)
    (hb_nn : ∀ t ∈ Icc a b, 0 ≤ b_wt t)
    (hx_eq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, x t - x s = ∫ u in s..t, v u)
    (hv_eq : ∀ t ∈ Icc a b, v t = v a + (g t - g a) + ∫ u in a..t, F u)
    (hF_le : ∀ t ∈ Icc a b, ‖F t‖ ≤ b_wt t * ‖x t‖)
    (hx0 : x a = 0) (hv0 : v a = 0)
    (hg_le : ∀ t ∈ Icc a b, ‖g t - g a‖ ≤ E₀)
    (hMa : ∫ t in a..b, |t - a| * b_wt t ≤ C_M) :
    (∀ t ∈ Icc a b, ‖v t‖ ≤ (1 + C_M * Real.exp C_M) * E₀) ∧
    (∫ t in a..b, ‖F t‖ ≤ C_M * Real.exp C_M * E₀) := by
  have hE₀_bd : ∀ t ∈ Icc a b, ‖v a‖ + ‖g t - g a‖ ≤ E₀ := fun t ht => by
    rw [hv0, norm_zero, zero_add]; exact hg_le t ht
  have hfm := (first_moment_estimate_forward hab hlen hCM hE₀ hv_int hF_int hb_int hb_nn
    hx_eq hv_eq hF_le hE₀_bd).1 hMa
  simpa [hx0] using hfm

/-- Step 2 of Lemma `l:hardpredict` (core comparison to the left of the pin at `b`):
Applying `first_moment_estimate_backward` from `Section1.FirstMoment` bounds the Coulomb force
difference `∫_a^b ‖F(u)‖ du` directly by `C_M exp(C_M) E₀`! -/
theorem lemma_2_3_hardpredict_core_backward
    {a b C_M E₀ : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) (hCM : 0 ≤ C_M) (hE₀ : 0 ≤ E₀)
    {x v g F : ℝ → R3} {b_wt : ℝ → ℝ}
    (hv_int : IntervalIntegrable v volume a b)
    (hF_int : IntervalIntegrable F volume a b)
    (hb_int : IntervalIntegrable b_wt volume a b)
    (hb_nn : ∀ t ∈ Icc a b, 0 ≤ b_wt t)
    (hx_eq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, x t - x s = ∫ u in s..t, v u)
    (hv_eq : ∀ t ∈ Icc a b, v t = v b + (g t - g b) + ∫ u in b..t, F u)
    (hF_le : ∀ t ∈ Icc a b, ‖F t‖ ≤ b_wt t * ‖x t‖)
    (hx0 : x b = 0) (hv0 : v b = 0)
    (hg_le : ∀ t ∈ Icc a b, ‖g t - g b‖ ≤ E₀)
    (hMb : ∫ t in a..b, |t - b| * b_wt t ≤ C_M) :
    (∀ t ∈ Icc a b, ‖v t‖ ≤ (1 + C_M * Real.exp C_M) * E₀) ∧
    (∫ t in a..b, ‖F t‖ ≤ C_M * Real.exp C_M * E₀) := by
  have hE₀_bd : ∀ t ∈ Icc a b, ‖v b‖ + ‖g t - g b‖ ≤ E₀ := fun t ht => by
    rw [hv0, norm_zero, zero_add]; exact hg_le t ht
  have hfm := (first_moment_estimate_backward hab hlen hCM hE₀ hv_int hF_int hb_int hb_nn
    hx_eq hv_eq hF_le hE₀_bd).1 hMb
  simpa [hx0] using hfm

end Section2
end CoulombR3
