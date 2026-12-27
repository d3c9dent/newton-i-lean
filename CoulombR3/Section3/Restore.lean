import Mathlib
import CoulombR3.Section3.Jacobian

/-!
# Section 3.7: Restoring a Deleted Bridge (`s:restore`)

Formalizes Lemma 3.7 (`l:slowtransfer`) and Proposition 3.8 (`p:restore`)
(`Coulomb_R3_readable.tex`, lines 3461–3539):
- `boxScaleP0` (`eq:boxscale`): `P_0 = R_0 * N^{3 d}` with `R_0 = N^{-1/2}`.
- `lemma_3_7_slowtransfer` (`eq:slowresponse`): relative phase stability on a paired edge
  via the second line of `(eq:firstmoment)`.
- `gronwall_chain_bound` (Step 3 of `p:restore`, also reused in Section 3.9 `s:treecompare`):
  `m'` successive Gronwall transfers of total length `l`, each with primitive error `P` and
  crossing error `b_i`, give final phase error at most `exp(C l) (y_0 + 2 m' P + ∑ b_i)`.
- `proposition_3_8_restore` (`eq:compareroot`): combining Step 1–2 primitive error
  `P ≤ c₁ P_0 / L + c₂ Y / L^2` with Step 3 Gronwall propagation along the spanning tree `D`
  and absorption yields `Y ≤ C P_0`.
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: Box scale `P_0` `(eq:boxscale)` -/

/-- The coarse bridge-comparison box scale `P_0 = N^{-1/2} * N^{3 d}` of `(eq:boxscale)`. -/
noncomputable def boxScaleP0 (N d : ℝ) : ℝ := N ^ (-(1 / 2 : ℝ)) * N ^ (3 * d)

theorem boxScaleP0_pos {N d : ℝ} (hN : 0 < N) : 0 < boxScaleP0 N d :=
  mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hN _)

theorem boxScaleP0_eq_rpow {N d : ℝ} (hN : 0 < N) :
    boxScaleP0 N d = N ^ (3 * d - 1 / 2) := by
  unfold boxScaleP0
  rw [← Real.rpow_add hN]
  congr 1; ring

/-! ### Part 2: Lemma `l:slowtransfer` (`eq:slowresponse`) -/

/-- Lemma `l:slowtransfer` (`eq:slowresponse`):
On a paired edge with `∫ b ≤ C_b N^{3 ν'}` and field-error primitive `≤ C_E N^{-1/3 + ν'} Y`,
applying the second line of `(eq:firstmoment)` from `t_0` and integrating velocity yields
`sup (|δy| + |δv|) ≤ C_st N^{3 ν'} (|δy(t_0)| + |δv(t_0)| + sup |δg| + N^{-1/3 + ν'} Y)`. -/
theorem lemma_3_7_slowtransfer
    {N ν' dy0 dv0 dg Y sup_phase C_mom C_E : ℝ}
    (hN : 0 < N) (hC_mom : 0 ≤ C_mom) (hC_E : 1 ≤ C_E)
    (hdy : 0 ≤ dy0) (hdv : 0 ≤ dv0) (hdg : 0 ≤ dg) (hY : 0 ≤ Y)
    (hbound : sup_phase ≤ C_mom * N ^ (3 * ν') *
      (dy0 + dv0 + (dg + C_E * N ^ (-(1 / 3 : ℝ) + ν') * Y))) :
    sup_phase ≤ (C_mom * C_E) * N ^ (3 * ν') *
      (dy0 + dv0 + dg + N ^ (-(1 / 3 : ℝ) + ν') * Y) := by
  have hN3_nn : 0 ≤ N ^ (3 * ν') := Real.rpow_nonneg (le_of_lt hN) _
  have hNE_nn : 0 ≤ N ^ (-(1 / 3 : ℝ) + ν') := Real.rpow_nonneg (le_of_lt hN) _
  have hinner : dy0 + dv0 + (dg + C_E * N ^ (-(1 / 3 : ℝ) + ν') * Y) ≤
      C_E * (dy0 + dv0 + dg + N ^ (-(1 / 3 : ℝ) + ν') * Y) := by
    nlinarith [mul_nonneg hNE_nn hY]
  calc sup_phase
      ≤ C_mom * N ^ (3 * ν') * (dy0 + dv0 + (dg + C_E * N ^ (-(1 / 3 : ℝ) + ν') * Y)) := hbound
    _ ≤ C_mom * N ^ (3 * ν') * (C_E * (dy0 + dv0 + dg + N ^ (-(1 / 3 : ℝ) + ν') * Y)) :=
        mul_le_mul_of_nonneg_left hinner (mul_nonneg hC_mom hN3_nn)
    _ = (C_mom * C_E) * N ^ (3 * ν') * (dy0 + dv0 + dg + N ^ (-(1 / 3 : ℝ) + ν') * Y) := by ring

/-! ### Part 3: Step 3 — Gronwall chain propagation along a tree path -/

/-- Step 3 of Proposition `p:restore` (and reused in Section 3.9 `s:treecompare`):
Suppose a sequence of phase errors `y 0, y 1, ..., y m'` satisfies at each transfer step `i < m'`
(of duration `len i ≥ 0`, with primitive error `P ≥ 0` and crossing error `b i ≥ 0`):
`y (i + 1) ≤ Real.exp (C * len i) * (y i + 2 * P) + b i`.
Then with total length `l = ∑ i, len i`, we have
`y m' ≤ Real.exp (C * l) * (y 0 + 2 * m' * P + ∑ i, b i)`. -/
theorem gronwall_chain_bound {C P : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P) :
    ∀ (m' : ℕ) (y : ℕ → ℝ) (len b : ℕ → ℝ),
      0 ≤ y 0 →
      (∀ i < m', 0 ≤ len i) →
      (∀ i < m', 0 ≤ b i) →
      (∀ i < m', y (i + 1) ≤ Real.exp (C * len i) * (y i + 2 * P) + b i) →
      y m' ≤ Real.exp (C * (∑ i ∈ Finset.range m', len i)) *
        (y 0 + 2 * (m' : ℝ) * P + ∑ i ∈ Finset.range m', b i) := by
  intro m'
  induction m' with
  | zero =>
    intro y len b _ _ _ _
    simp
  | succ k ih =>
    intro y len b hy0 hlen hb hstep
    have ih' := ih y len b hy0
      (fun i hi => hlen i (Nat.lt_succ_of_lt hi))
      (fun i hi => hb i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlen_k : 0 ≤ len k := hlen k (Nat.lt_succ_self k)
    have hsum_len_nn : 0 ≤ ∑ i ∈ Finset.range k, len i :=
      Finset.sum_nonneg fun i hi => hlen i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    have hexp_k_ge1 : 1 ≤ Real.exp (C * len k) :=
      Real.one_le_exp (mul_nonneg hC hlen_k)
    have hexp_prev_ge1 : 1 ≤ Real.exp (C * ∑ i ∈ Finset.range k, len i) :=
      Real.one_le_exp (mul_nonneg hC hsum_len_nn)
    have hexp_all_ge1 : 1 ≤ Real.exp (C * (∑ i ∈ Finset.range (k + 1), len i)) := by
      rw [Finset.sum_range_succ, mul_add, Real.exp_add]
      nlinarith
    have hstep_k := hstep k (Nat.lt_succ_self k)
    have hb_k : 0 ≤ b k := hb k (Nat.lt_succ_self k)
    have h2P : 2 * P ≤ Real.exp (C * ∑ i ∈ Finset.range k, len i) * (2 * P) := by
      nlinarith
    have hbk_le : b k ≤ Real.exp (C * (∑ i ∈ Finset.range (k + 1), len i)) * b k := by
      nlinarith
    have hexp_eq : Real.exp (C * ∑ i ∈ Finset.range (k + 1), len i) =
        Real.exp (C * ∑ i ∈ Finset.range k, len i) * Real.exp (C * len k) := by
      rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    have hmul : Real.exp (C * len k) * (y k + 2 * P) ≤
        Real.exp (C * (∑ i ∈ Finset.range (k + 1), len i)) *
          (y 0 + 2 * (k : ℝ) * P + (∑ i ∈ Finset.range k, b i) + 2 * P) := by
      rw [hexp_eq]
      have h1 : y k + 2 * P ≤ Real.exp (C * ∑ i ∈ Finset.range k, len i) *
          (y 0 + 2 * (k : ℝ) * P + (∑ i ∈ Finset.range k, b i) + 2 * P) := by
        linarith
      calc Real.exp (C * len k) * (y k + 2 * P)
          ≤ Real.exp (C * len k) * (Real.exp (C * ∑ i ∈ Finset.range k, len i) *
              (y 0 + 2 * (k : ℝ) * P + (∑ i ∈ Finset.range k, b i) + 2 * P)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (C * ∑ i ∈ Finset.range k, len i) * Real.exp (C * len k) *
              (y 0 + 2 * (k : ℝ) * P + (∑ i ∈ Finset.range k, b i) + 2 * P) := by ring
    push_cast
    calc y (k + 1)
        ≤ Real.exp (C * len k) * (y k + 2 * P) + b k := hstep_k
      _ ≤ Real.exp (C * (∑ i ∈ Finset.range (k + 1), len i)) *
            (y 0 + 2 * (k : ℝ) * P + (∑ i ∈ Finset.range k, b i) + 2 * P) +
          Real.exp (C * (∑ i ∈ Finset.range (k + 1), len i)) * b k := add_le_add hmul hbk_le
      _ = Real.exp (C * (∑ i ∈ Finset.range (k + 1), len i)) *
            (y 0 + 2 * ((k : ℝ) + 1) * P + ∑ i ∈ Finset.range (k + 1), b i) := by
          rw [Finset.sum_range_succ (f := b) k]; ring

/-! ### Part 4: Proposition `p:restore` (`eq:compareroot`) -/

/-- Proposition `p:restore` (`eq:compareroot`):
Combining the Step 3 Gronwall chain bound along the spanning tree `D` from the fixed root
(`y_initial = 0`, at most `G` restored bridges each costing `C_bridge * P_0`, total length `≤ l_max`,
at most `m_max` transfers) with the Step 1–2 primitive error bound `P ≤ η_P * P_0 + η_Y * Y`,
absorption yields `Y ≤ 2 * exp(C * l_max) * (2 * m_max * η_P + G * C_bridge) * P_0`
once `2 * exp(C * l_max) * m_max * η_Y ≤ 1 / 2`. -/
theorem proposition_3_8_restore
    {C l_max P₀ Y P η_P η_Y C_bridge : ℝ} {m_max G : ℕ}
    (hY_nn : 0 ≤ Y)
    (hchain : Y ≤ Real.exp (C * l_max) * (2 * (m_max : ℝ) * P + (G : ℝ) * C_bridge * P₀))
    (hP_bound : P ≤ η_P * P₀ + η_Y * Y)
    (hsmall : Real.exp (C * l_max) * (2 * (m_max : ℝ) * η_Y) ≤ 1 / 2) :
    Y ≤ 2 * Real.exp (C * l_max) * (2 * (m_max : ℝ) * η_P + (G : ℝ) * C_bridge) * P₀ := by
  have hexp_nn : 0 ≤ Real.exp (C * l_max) := le_of_lt (Real.exp_pos _)
  have hm_nn : 0 ≤ 2 * (m_max : ℝ) := by positivity
  have h1 : 2 * (m_max : ℝ) * P ≤ 2 * (m_max : ℝ) * η_P * P₀ + 2 * (m_max : ℝ) * η_Y * Y := by
    have := mul_le_mul_of_nonneg_left hP_bound hm_nn
    linarith
  have h2 : Y ≤ Real.exp (C * l_max) *
      ((2 * (m_max : ℝ) * η_P + (G : ℝ) * C_bridge) * P₀) +
      (Real.exp (C * l_max) * (2 * (m_max : ℝ) * η_Y)) * Y := by
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_right h1 ((G : ℝ) * C_bridge * P₀)) hexp_nn
    linarith
  have h3 : (Real.exp (C * l_max) * (2 * (m_max : ℝ) * η_Y)) * Y ≤ (1 / 2) * Y :=
    mul_le_mul_of_nonneg_right hsmall hY_nn
  linarith

end Section3
end CoulombR3
