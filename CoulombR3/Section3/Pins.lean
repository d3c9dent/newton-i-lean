import Mathlib
import CoulombR3.Section3.Diagonal

/-!
# Section 3.4: Coordinates and Their Times (`s:pins`)

Formalizes the scale hierarchy, negative-time shear Jacobian, resampling factor,
and stamp-variation retention of Section 3.4 (`Coulomb_R3_readable.tex`, lines 3149–3290):
- `CoordPowers`: the successive exponent hierarchy `(eq:coordpowers)`.
- `negTimeShearMatrix` & `negTimeShearMatrix_det`: the negative-time shear
  `(x, u) ↦ (x - t u, u)` has determinant `1`, so equality and Jacobians may use `p_e = (t_e)_+`.
- `goodtimes_resampling_bound`: Step 2 of Lemma `l:goodtimes` — replacing restricted
  coordinates by independent draws of probability at least `1/40` loses at most `40^k`.
- `goodtimes_retainu_bound`: Step 3 of Lemma `l:goodtimes` (`eq:retainu`) — after `O(1)`
  arbitrary stamp changes and remaining shifts of at most `1` stamp, `u(H) ≤ U_*`.
-/

open Matrix
open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: Successive exponent hierarchy `(eq:coordpowers)` -/

/-- The scale and exponent hierarchy of `(eq:coordpowers)` between consecutive scales `ν > ν'`. -/
structure CoordPowers (J_star : ℕ) where
  G : ℕ
  ν : ℝ
  ν' : ℝ
  ε : ℝ
  a : Fin J_star → ℝ
  b : Fin J_star → ℝ
  hν_pos : 0 < ν'
  hν_lt : ν' < ν
  hε_pos : 0 < ε
  ha_pos : ∀ j, 0 < a j
  hb_pos : ∀ j, 0 < b j
  hb1 : ∀ (h0 : 0 < J_star), b ⟨0, h0⟩ < (ν / 1000) / 10000
  hb_step : ∀ j (hj : j + 1 < J_star), b ⟨j + 1, hj⟩ < a ⟨j, Nat.lt_of_succ_lt hj⟩ / 10000
  ha_le_b : ∀ j, a j < b j
  hlast : ∀ (hJ : 0 < J_star),
    100 * ((G : ℝ) + 1) * (ε + ν') < a ⟨J_star - 1, Nat.sub_lt hJ Nat.one_pos⟩ / 1000

/-- Derived bound: `χ = ν / 1000` is positive, and for every stage `j`, `b j < χ / 10^4`
when `a` and `b` descend. -/
theorem CoordPowers.b_lt_chi_div {J_star : ℕ} (P : CoordPowers J_star) (j : Fin J_star) :
    P.b j < (P.ν / 1000) / 10000 := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero => exact P.hb1 hk
  | succ i ih =>
    have hi : i < J_star := Nat.lt_of_succ_lt hk
    have h1 := P.hb_step i hk
    have h2 := P.ha_le_b ⟨i, hi⟩
    have h3 : P.a ⟨i, hi⟩ / 10000 < P.b ⟨i, hi⟩ := by linarith [P.ha_pos ⟨i, hi⟩]
    exact lt_trans (lt_trans h1 h3) (ih hi)

/-- The last stage lower bound `100 (G + 1) (ε + ν') < a_{J_*} / 1000` propagates to every
earlier stage `a_j` since `a` is strictly decreasing. -/
theorem CoordPowers.eps_nu_lt_a_div {J_star : ℕ} (P : CoordPowers J_star)
    (j : Fin J_star) :
    100 * ((P.G : ℝ) + 1) * (P.ε + P.ν') < P.a j / 1000 := by
  have hdec : ∀ (m n : ℕ) (hm : m < J_star) (hn : n < J_star), m ≤ n →
      P.a ⟨n, hn⟩ ≤ P.a ⟨m, hm⟩ := by
    intro m n hm hn hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k hmk ih =>
      have hk : k < J_star := Nat.lt_of_succ_lt hn
      have hstep : P.a ⟨k + 1, hn⟩ < P.a ⟨k, hk⟩ := by
        have h1 := P.ha_le_b ⟨k + 1, hn⟩
        have h2 := P.hb_step k hn
        have h3 : P.a ⟨k, hk⟩ / 10000 < P.a ⟨k, hk⟩ := by linarith [P.ha_pos ⟨k, hk⟩]
        exact lt_trans (lt_trans h1 h2) h3
      exact le_trans (le_of_lt hstep) (ih hk)
  have hJ : 0 < J_star := Fin.pos j
  have hlast := P.hlast hJ
  have hle := hdec j.val (J_star - 1) j.isLt (Nat.sub_lt hJ Nat.one_pos) (Nat.le_sub_one_of_lt j.isLt)
  linarith

/-! ### Part 2: Negative-time shear has unit Jacobian -/

/-- The `2d × 2d` block matrix `[[I, -t I], [0, I]]` representing the negative-time free-motion
shear `(x, u) ↦ (x - t u, u)` from `t < 0` to `p_e = 0`. -/
def negTimeShearMatrix {n : Type*} [DecidableEq n] (t : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 1 (-t • (1 : Matrix n n ℝ)) 0 1

/-- The negative-time shear matrix has determinant `1`, justifying the replacement of `t_e < 0`
by `p_e = (t_e)_+ = 0` for equality and Jacobians in Section 3.4. -/
theorem negTimeShearMatrix_det {n : Type*} [Fintype n] [DecidableEq n] (t : ℝ) :
    (negTimeShearMatrix (n := n) t).det = 1 := by
  unfold negTimeShearMatrix
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Positive-prefix projection `p_e = (t_e)_+ = max t_e 0`. -/
def posPrefixTime (t : ℝ) : ℝ := max t 0

theorem posPrefixTime_nonneg (t : ℝ) : 0 ≤ posPrefixTime t := le_max_right t 0

theorem posPrefixTime_le_of_le {t s : ℝ} (hs : 0 ≤ s) (ht : t ≤ s) :
    posPrefixTime t ≤ s := max_le ht hs

theorem abs_sub_posPrefixTime_le (t₁ t₂ : ℝ) :
    |posPrefixTime t₁ - posPrefixTime t₂| ≤ |t₁ - t₂| := by
  unfold posPrefixTime
  rcases le_total t₁ 0 with h1 | h1 <;> rcases le_total t₂ 0 with h2 | h2
  · simp [max_eq_right h1, max_eq_right h2]
  · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left h1, max_eq_left h2]

/-! ### Part 3: Lemma `l:goodtimes` — Step 2 resampling bound and Step 3 `u(H) ≤ U_*` -/

/-- Step 2 of Lemma `l:goodtimes`:
Suppose `W_old` is bounded above by the product of `k` edge masses `∏ e, w e`,
and on each edge `e` the replacement admissible set has mass `w_new e ≥ (1 / 40) * w e`.
Then `W_old ≤ 40^k * ∏ e, w_new e`. -/
theorem goodtimes_resampling_bound {ι : Type*} (E : Finset ι)
    (w w_new : ι → ℝ)
    (hw_nn : ∀ e ∈ E, 0 ≤ w e)
    (hfrac : ∀ e ∈ E, (1 / 40 : ℝ) * w e ≤ w_new e) :
    (∏ e ∈ E, w e) ≤ (40 : ℝ) ^ E.card * (∏ e ∈ E, w_new e) := by
  have hle : ∀ e ∈ E, w e ≤ 40 * w_new e := by
    intro e he
    have := hfrac e he
    linarith
  have hprod : ∏ e ∈ E, w e ≤ ∏ e ∈ E, (40 * w_new e) := by
    induction E using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hwa : 0 ≤ w a := hw_nn a (Finset.mem_insert_self a s)
      have hlea : w a ≤ 40 * w_new a := hle a (Finset.mem_insert_self a s)
      have hws : 0 ≤ ∏ e ∈ s, w e :=
        Finset.prod_nonneg fun e he => hw_nn e (Finset.mem_insert_of_mem he)
      have ih' := ih (fun e he => hw_nn e (Finset.mem_insert_of_mem he))
        (fun e he => hfrac e (Finset.mem_insert_of_mem he))
        (fun e he => hle e (Finset.mem_insert_of_mem he))
      exact mul_le_mul hlea ih' hws (le_trans hwa hlea)
  calc ∏ e ∈ E, w e
      ≤ ∏ e ∈ E, (40 * w_new e) := hprod
    _ = (∏ _e ∈ E, (40 : ℝ)) * (∏ e ∈ E, w_new e) := Finset.prod_mul_distrib
    _ = (40 : ℝ) ^ E.card * (∏ e ∈ E, w_new e) := by rw [Finset.prod_const]

/-- Step 2 of Lemma `l:goodtimes` applied to a graph sum: if `∑_H c(H) * W_old(H) ≥ Z / 2`
and `W_old(H) ≤ C^{k(H)} * W_new(H)` for every `H`, then `∑_H C^{k(H)} * c(H) * W_new(H) ≥ Z / 2`. -/
theorem lemma_3_4_goodtimes_sum {ι : Type*} (S : Finset ι)
    (c W_old W_new : ι → ℝ) (k : ι → ℕ) {C Z : ℝ}
    (hc : ∀ h ∈ S, 0 ≤ c h)
    (hZ : Z / 2 ≤ ∑ h ∈ S, c h * W_old h)
    (hrep : ∀ h ∈ S, W_old h ≤ C ^ (k h) * W_new h) :
    Z / 2 ≤ ∑ h ∈ S, C ^ (k h) * (c h * W_new h) := by
  refine le_trans hZ (Finset.sum_le_sum fun h hh => ?_)
  have h1 := mul_le_mul_of_nonneg_left (hrep h hh) (hc h hh)
  linarith

/-- Step 3 of Lemma `l:goodtimes` (`eq:retainu`):
Starting from `u_old ≤ 100 * B`, if `k_arb ≤ C_arb` edges receive arbitrary stamp changes
(each costing at most `2` in `u`) and the remaining `k_shift ≤ k` edges shift by at most
`1` stamp (contributing at most `2 * k / m` via `eq:complex`), then for `k ≤ 100 * c * m`
(since `m ≥ L`) we obtain `u_new ≤ 100 * B + 2 * C_arb + 200 * c =: U_*`, independent of `N`. -/
theorem goodtimes_retainu_bound {u_old u_new B C_arb c : ℝ} {k m : ℕ}
    (hm : 0 < m)
    (hu_old : u_old ≤ 100 * B)
    (hk : (k : ℝ) ≤ 100 * c * (m : ℝ))
    (hchange : u_new ≤ u_old + 2 * C_arb + 2 * (k : ℝ) / (m : ℝ)) :
    u_new ≤ 100 * B + 2 * C_arb + 200 * c := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiv : 2 * (k : ℝ) / (m : ℝ) ≤ 200 * c := by
    rw [div_le_iff₀ hm_pos]
    linarith
  linarith

end Section3
end CoulombR3
