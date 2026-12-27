import Mathlib
import CoulombR3.Section2.Dominant
import CoulombR3.Section3.Words

/-!
# Section 3.2: Response from the Exterior (`s:external`)

Formalizes the core estimates of Section 3.2 (`Coulomb_R3_readable.tex`, lines 2898–2979):
- `supportSumF`: the capped, bounded-variation support weight
  `F(D) = b(D) * ∑_{u(D) ≤ C_*'} ∏_{e ∈ D} w_{e, l_e}`.
- `support_sum_abswords` (`eq:abswords`): for supports of `n ≤ 2 c L` edges and rank `j ≤ R`,
  `∑_D F(D) ≤ exp(2 n / c) * N^{ε + t_j}`.
- `support_sum_relwords` (`eq:relwords`): for supports meeting `V(H)` and edge-disjoint from `H`
  with rank increment `j = g(H ∪ D) - g(H)`,
  `∑_D F(D) ≤ exp(203 n / c) * N^ε * ℰ_j(H) ≤ exp(203 n / c) * N^{2ε - α j}`.
- `extWeightB` and `factorial_weights_summable` (`eq:factorials`):
  `∑_{n=1}^{n_*} exp(41 n / c) B_n ≤ (R + 1) (1 + x)^{R + 1} exp(C₉ T x) ≤ N^ε` and
  `B_{n_*} ≤ exp(-41 n_* / c) N^ε ≤ N^{-40}`.
- `proposition_3_2_outside_absorption` (`p:outside`, `eq:return`):
  absorption of the boundary stopping terms (`N^{-15} Y`) gives `Y ≤ N^2` and
  return integral `≤ N^{-min(α, σ₀) / 2}`.
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

open CoulombR3.Section2

/-! ### Part 1: Support sums `(eq:abswords)` and `(eq:relwords)` -/

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Support weight `F(D) = b(D) * ∑_{stamps on D : u(D) ≤ C_*'} ∏_{e ∈ D} w_{e, l_e}`. -/
noncomputable def supportSumF
    (M Cstar' : ℝ) (w : Sym2 V → ℝ) {m : ℕ} (wl : Sym2 V → Fin m → ℝ)
    (D : G.Subgraph) : ℝ :=
  capFactor M w D *
    ∑ H : ConnStampedSubgraph G (Fin m),
      if H.1.sub = D ∧ stampVariation (H : StampedSubgraph G (Fin m)) ≤ Cstar'
      then edgeWeightProd wl (H : StampedSubgraph G (Fin m)) else 0

lemma supportSumF_nonneg (M Cstar' : ℝ) (w : Sym2 V → ℝ) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l) (D : G.Subgraph) :
    0 ≤ supportSumF (G := G) M Cstar' w wl D := by
  unfold supportSumF
  refine mul_nonneg (capFactor_pos M w D).le ?_
  refine Finset.sum_nonneg fun H _ => ?_
  split_ifs
  · exact edgeWeightProd_nonneg wl hwl _
  · exact le_rfl

/-- Equation `(eq:abswords)` of Section 3.2:
For any finite family `S` of connected subgraphs `D` of `n` edges and rank `j`,
`∑_{D ∈ S} F(D) ≤ exp(n² / (c² L) + L (C_*')² / B²) * Z_j`.
When `n ≤ 2 c L`, `(C_*')² / B² ≤ ε`, and `Z_j ≤ N^{t_j}`, this gives `≤ exp(2 n / c) * N^{ε + t_j}`. -/
theorem support_sum_abswords
    [DecidableEq V] [DecidableRel G.Adj]
    (F : Finset (Sym2 V))
    {M c B N Cstar' ε t_j : ℝ} (hc : 0 < c) (_hB : 0 < B) (hN : 1 < N)
    (_hCstar : 0 ≤ Cstar')
    (w : Sym2 V → ℝ) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l)
    (n j : ℕ) (S : Finset G.Subgraph)
    (hS_edges : ∀ D ∈ S, D.edgeSet.ncard = n)
    (hS_rank : ∀ D ∈ S, ∀ H : ConnStampedSubgraph G (Fin m),
      H.1.sub = D → stampedRank F (H : StampedSubgraph G (Fin m)) = j)
    (hn_le : (n : ℝ) ≤ 2 * c * Real.log N)
    (hB_large : Cstar' ^ 2 / B ^ 2 ≤ ε)
    (hZ : rankSum F (weightP (G := G) M c B (Real.log N) w wl) j ≤ N ^ t_j) :
    ∑ D ∈ S, supportSumF (G := G) M Cstar' w wl D ≤
      Real.exp (2 * (n : ℝ) / c) * N ^ (ε + t_j) := by
  let L := Real.log N
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hLpos : 0 < L := Real.log_pos hN
  let W := weightP (G := G) M c B L w wl
  have hW0 : ∀ H, 0 ≤ W H := fun H => weightP_nonneg M c B L w wl hwl H
  set penMax : ℝ := (n : ℝ) ^ 2 / (c ^ 2 * L) + L * Cstar' ^ 2 / B ^ 2
  -- First prove `∑ D ∈ S, F(D) ≤ exp(penMax) * rankSum F W j`
  have hstep1 : ∑ D ∈ S, supportSumF (G := G) M Cstar' w wl D ≤
      Real.exp penMax * rankSum F W j := by
    have hinner : ∀ D ∈ S,
        supportSumF (G := G) M Cstar' w wl D ≤
          Real.exp penMax *
            ∑ H : ConnStampedSubgraph G (Fin m),
              if H.1.sub = D ∧ stampedRank F (H : StampedSubgraph G (Fin m)) = j
              then W H else 0 := by
      intro D hD
      unfold supportSumF
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro H _
      by_cases hcond : H.1.sub = D ∧ stampVariation (H : StampedSubgraph G (Fin m)) ≤ Cstar'
      · have hrk : stampedRank F (H : StampedSubgraph G (Fin m)) = j := hS_rank D hD H hcond.1
        simp only [hcond, and_self, ↓reduceIte, hrk]
        unfold W weightP
        rw [hcond.1]
        have hS_le : penaltyS c B L (H : StampedSubgraph G (Fin m)) ≤ penMax := by
          unfold penaltyS penMax
          have hk : edgeCount (H : StampedSubgraph G (Fin m)) = n := by
            rw [edgeCount_eq_ncard, hcond.1]; exact hS_edges D hD
          rw [hk]
          have hu_nn : 0 ≤ stampVariation (H : StampedSubgraph G (Fin m)) := stampVariation_nonneg _
          have hu_sq : stampVariation (H : StampedSubgraph G (Fin m)) ^ 2 ≤ Cstar' ^ 2 :=
            pow_le_pow_left₀ hu_nn hcond.2 2
          have hdiv : L * stampVariation (H : StampedSubgraph G (Fin m)) ^ 2 / B ^ 2 ≤
              L * Cstar' ^ 2 / B ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu_sq hLpos.le) (sq_nonneg B)
          linarith
        have hexp_ge : 1 ≤ Real.exp penMax * Real.exp (-penaltyS c B L (H : StampedSubgraph G (Fin m))) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        have hnn : 0 ≤ capFactor M w D * edgeWeightProd wl (H : StampedSubgraph G (Fin m)) :=
          mul_nonneg (capFactor_pos M w D).le (edgeWeightProd_nonneg wl hwl _)
        have hmul := mul_le_mul_of_nonneg_right hexp_ge hnn
        linarith [show Real.exp penMax *
            (Real.exp (-penaltyS c B L (H : StampedSubgraph G (Fin m))) *
              capFactor M w D * edgeWeightProd wl (H : StampedSubgraph G (Fin m))) =
            Real.exp penMax * Real.exp (-penaltyS c B L (H : StampedSubgraph G (Fin m))) *
              (capFactor M w D * edgeWeightProd wl (H : StampedSubgraph G (Fin m))) by ring]
      · simp only [hcond, ↓reduceIte, mul_zero]
        split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (hW0 H)
        · exact mul_nonneg (Real.exp_pos _).le le_rfl
    calc ∑ D ∈ S, supportSumF (G := G) M Cstar' w wl D
        ≤ ∑ D ∈ S, Real.exp penMax *
            ∑ H : ConnStampedSubgraph G (Fin m),
              (if H.1.sub = D ∧ stampedRank F (H : StampedSubgraph G (Fin m)) = j then W H else 0) :=
          Finset.sum_le_sum hinner
      _ = Real.exp penMax *
            ∑ H : ConnStampedSubgraph G (Fin m),
              ∑ D ∈ S, (if H.1.sub = D ∧ stampedRank F (H : StampedSubgraph G (Fin m)) = j then W H else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ Real.exp penMax * rankSum F W j := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          unfold rankSum
          apply Finset.sum_le_sum
          intro H _
          by_cases hmem : H.1.sub ∈ S ∧ stampedRank F (H : StampedSubgraph G (Fin m)) = j
          · simp only [hmem.2, ↓reduceIte]
            rw [Finset.sum_eq_single H.1.sub]
            · simp
            · intro D _ hne; simp [hne.symm]
            · intro hnot; exact absurd hmem.1 hnot
          · have hzero : ∑ D ∈ S,
                (if H.1.sub = D ∧ stampedRank F (H : StampedSubgraph G (Fin m)) = j then W H else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro D hD
              split_ifs with hcnd
              · exfalso; exact hmem ⟨hcnd.1 ▸ hD, hcnd.2⟩
              · rfl
            rw [hzero]
            split_ifs <;> [exact hW0 H; exact le_rfl]
  -- Bound `penMax ≤ 2 n / c + ε L`
  have hpen_le : penMax ≤ 2 * (n : ℝ) / c + ε * L := by
    unfold penMax
    have h1 : (n : ℝ) ^ 2 / (c ^ 2 * L) ≤ 2 * (n : ℝ) / c := by
      rw [div_le_div_iff₀ (mul_pos (pow_pos hc 2) hLpos) hc]
      have hmul : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) * (2 * c * L) :=
        mul_le_mul_of_nonneg_left hn_le (Nat.cast_nonneg n)
      nlinarith [sq (n : ℝ)]
    have h2 : L * Cstar' ^ 2 / B ^ 2 ≤ ε * L := by
      have : L * Cstar' ^ 2 / B ^ 2 = (Cstar' ^ 2 / B ^ 2) * L := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hB_large hLpos.le
    linarith
  have hexp_le : Real.exp penMax ≤ Real.exp (2 * (n : ℝ) / c) * N ^ ε := by
    have hNe : N ^ ε = Real.exp (ε * L) := by
      rw [Real.rpow_def_of_pos hNpos]; congr 1; simp only [L]; ring
    rw [hNe, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hpen_le
  have hZ_nn : 0 ≤ rankSum F W j :=
    Finset.sum_nonneg fun H _ => by split_ifs <;> [exact hW0 H; exact le_rfl]
  calc ∑ D ∈ S, supportSumF (G := G) M Cstar' w wl D
      ≤ Real.exp penMax * rankSum F W j := hstep1
    _ ≤ (Real.exp (2 * (n : ℝ) / c) * N ^ ε) * N ^ t_j :=
        mul_le_mul hexp_le hZ hZ_nn (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hNpos.le _))
    _ = Real.exp (2 * (n : ℝ) / c) * N ^ (ε + t_j) := by
        rw [mul_assoc, ← Real.rpow_add hNpos]

/-! ### Part 2: Summability of factorial weights `(eq:factorials)` -/

/-- Factorial weight `B_n = (C₈ A₀ L)^n * exp(203 n / c) * L_n(C₉ T)` of Step 2 in `p:outside`. -/
noncomputable def extWeightB (R : ℕ) (C₈ C₉ A₀ L c T : ℝ) (n : ℕ) : ℝ :=
  (C₈ * A₀ * L) ^ n * Real.exp (203 * (n : ℝ) / c) * walkLn R n (C₉ * T)

lemma extWeightB_nonneg (R : ℕ) {C₈ C₉ A₀ L c T : ℝ}
    (hC₈ : 0 ≤ C₈) (hC₉ : 0 ≤ C₉) (hA₀ : 0 ≤ A₀) (hL : 0 ≤ L) (hT : 0 ≤ T) (n : ℕ) :
    0 ≤ extWeightB R C₈ C₉ A₀ L c T n := by
  unfold extWeightB
  exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) n) (Real.exp_pos _).le)
    (walkLn_nonneg R n (mul_nonneg hC₉ hT))

/-- Step 2 of Proposition `p:outside` (`eq:factorials`):
With `x = C₈ A₀ L exp(244 / c)` and `n_* ≥ c L`,
1. `∑_{n=1}^{n_*} exp(41 n / c) B_n ≤ (R + 1) (1 + x)^{R + 1} exp(C₉ T x)`.
2. When `(R + 1) (1 + x)^{R + 1} exp(C₉ T x) ≤ N^ε` (with `0 < ε < 1`, `N > 1`, `c > 0`),
   we have `∑_{n=1}^{n_*} B_n ≤ N^ε` and `B_{n_*} ≤ exp(-41 n_* / c) N^ε ≤ N^{-40}`! -/
theorem factorial_weights_summable
    (R nStar : ℕ) (hnStar_pos : 1 ≤ nStar)
    {C₈ C₉ A₀ c T N ε : ℝ}
    (hC₈ : 0 ≤ C₈) (hC₉ : 0 ≤ C₉) (hA₀ : 0 ≤ A₀) (hc : 0 < c) (hT : 0 ≤ T)
    (hN : 1 < N) (hε1 : ε ≤ 1)
    (hnStar_ge : c * Real.log N ≤ (nStar : ℝ))
    (hsmall :
      let x := C₈ * A₀ * Real.log N * Real.exp (244 / c)
      ((R : ℝ) + 1) * (1 + x) ^ (R + 1) * Real.exp (C₉ * T * x) ≤ N ^ ε) :
    (∑ n ∈ Finset.Icc 1 nStar,
        Real.exp (41 * (n : ℝ) / c) * extWeightB R C₈ C₉ A₀ (Real.log N) c T n) ≤ N ^ ε ∧
    (∑ n ∈ Finset.Icc 1 nStar, extWeightB R C₈ C₉ A₀ (Real.log N) c T n) ≤ N ^ ε ∧
    extWeightB R C₈ C₉ A₀ (Real.log N) c T nStar ≤ N ^ (-40 : ℝ) := by
  let L := Real.log N
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hLpos : 0 < L := Real.log_pos hN
  set x : ℝ := C₈ * A₀ * L * Real.exp (244 / c)
  have hx_nn : 0 ≤ x := mul_nonneg (by positivity) (Real.exp_pos _).le
  -- Rewrite `exp(41 n / c) * B_n = x^n * L_n(C₉ T)`
  have hrew : ∀ n : ℕ,
      Real.exp (41 * (n : ℝ) / c) * extWeightB R C₈ C₉ A₀ L c T n =
        x ^ n * walkLn R n (C₉ * T) := by
    intro n
    unfold extWeightB
    have hexp : Real.exp (41 * (n : ℝ) / c) * Real.exp (203 * (n : ℝ) / c) =
        Real.exp (244 / c) ^ n := by
      rw [← Real.exp_add, ← Real.exp_natCast_mul]
      congr 1; ring
    calc Real.exp (41 * (n : ℝ) / c) *
          ((C₈ * A₀ * L) ^ n * Real.exp (203 * (n : ℝ) / c) * walkLn R n (C₉ * T))
        = (C₈ * A₀ * L) ^ n * (Real.exp (41 * (n : ℝ) / c) * Real.exp (203 * (n : ℝ) / c)) *
          walkLn R n (C₉ * T) := by ring
      _ = (C₈ * A₀ * L) ^ n * Real.exp (244 / c) ^ n * walkLn R n (C₉ * T) := by rw [hexp]
      _ = x ^ n * walkLn R n (C₉ * T) := by rw [← mul_pow]
  -- Bound `∑_{n ∈ Icc 1 nStar} x^n * L_n(C₉ T) ≤ (R + 1) (1 + x)^{R + 1} exp(C₉ T x)`
  have hsum_le : ∑ n ∈ Finset.Icc 1 nStar, x ^ n * walkLn R n (C₉ * T) ≤
      ((R : ℝ) + 1) * (1 + x) ^ (R + 1) * Real.exp (C₉ * T * x) := by
    -- Split `Icc 1 nStar` into `n ≤ R + 1` and `n > R + 1`
    have hsplit : ∑ n ∈ Finset.Icc 1 nStar, x ^ n * walkLn R n (C₉ * T) =
        (∑ n ∈ (Finset.Icc 1 nStar).filter (· ≤ R + 1), x ^ n * walkLn R n (C₉ * T)) +
        (∑ n ∈ (Finset.Icc 1 nStar).filter (fun n => ¬ n ≤ R + 1), x ^ n * walkLn R n (C₉ * T)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    -- Part A (`n ≤ R + 1`): `walkJn R n = 0`, so `walkLn = 1`, and `x^n ≤ (1 + x)^{R + 1}`
    have hpartA : ∑ n ∈ (Finset.Icc 1 nStar).filter (· ≤ R + 1), x ^ n * walkLn R n (C₉ * T) ≤
        ((R : ℝ) + 1) * (1 + x) ^ (R + 1) := by
      have hterm : ∀ n ∈ (Finset.Icc 1 nStar).filter (· ≤ R + 1),
          x ^ n * walkLn R n (C₉ * T) ≤ (1 + x) ^ (R + 1) := by
        intro n hn
        have hnR : n ≤ R + 1 := (Finset.mem_filter.mp hn).2
        have hJ0 : walkJn R n = 0 := by unfold walkJn; omega
        have hL1 : walkLn R n (C₉ * T) = 1 := by simp [walkLn, hJ0]
        rw [hL1, mul_one]
        calc x ^ n ≤ (1 + x) ^ n := pow_le_pow_left₀ hx_nn (by linarith) n
          _ ≤ (1 + x) ^ (R + 1) := pow_le_pow_right₀ (by linarith) hnR
      have hcard : ((Finset.Icc 1 nStar).filter (· ≤ R + 1)).card ≤ R + 1 := by
        have hsub : (Finset.Icc 1 nStar).filter (· ≤ R + 1) ⊆ Finset.Icc 1 (R + 1) := by
          intro n hn; rw [Finset.mem_filter, Finset.mem_Icc] at hn; rw [Finset.mem_Icc]; omega
        exact (Finset.card_le_card hsub).trans (by simp)
      calc ∑ n ∈ (Finset.Icc 1 nStar).filter (· ≤ R + 1), x ^ n * walkLn R n (C₉ * T)
          ≤ ∑ _n ∈ (Finset.Icc 1 nStar).filter (· ≤ R + 1), (1 + x) ^ (R + 1) :=
            Finset.sum_le_sum hterm
        _ = (((Finset.Icc 1 nStar).filter (· ≤ R + 1)).card : ℝ) * (1 + x) ^ (R + 1) := by simp
        _ ≤ ((R : ℝ) + 1) * (1 + x) ^ (R + 1) := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
            exact_mod_cast hcard
    -- Part B (`n ≥ R + 2`): `k = walkJn R n = n - (R + 1) ≥ 1`, so
    -- `x^n * L_n(C₉ T) ≤ x^{R + 1} * (C₉ T x)^k / k! ≤ (1 + x)^{R + 1} * (C₉ T x)^k / k!`
    have hpartB : ∑ n ∈ (Finset.Icc 1 nStar).filter (fun n => ¬ n ≤ R + 1), x ^ n * walkLn R n (C₉ * T) ≤
        (1 + x) ^ (R + 1) * (Real.exp (C₉ * T * x) - 1) := by
      have hterm : ∀ n ∈ (Finset.Icc 1 nStar).filter (fun n => ¬ n ≤ R + 1),
          x ^ n * walkLn R n (C₉ * T) ≤
            (1 + x) ^ (R + 1) * ((C₉ * T * x) ^ (n - (R + 1)) / ((n - (R + 1)).factorial : ℝ)) := by
        intro n hn
        have hnR : R + 1 < n := not_le.mp (Finset.mem_filter.mp hn).2
        have hJeq : walkJn R n = n - (R + 1) := by unfold walkJn; omega
        have hLn := walkLn_le_pow_div_factorial R n (mul_nonneg hC₉ hT)
        rw [hJeq] at hLn
        have hx_split : x ^ n = x ^ (R + 1) * x ^ (n - (R + 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' hnR.le]
        have hx_le : x ^ (R + 1) ≤ (1 + x) ^ (R + 1) := pow_le_pow_left₀ hx_nn (by linarith) _
        calc x ^ n * walkLn R n (C₉ * T)
            ≤ x ^ n * ((C₉ * T) ^ (n - (R + 1)) / ((n - (R + 1)).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hLn (pow_nonneg hx_nn n)
          _ = x ^ (R + 1) * ((C₉ * T * x) ^ (n - (R + 1)) / ((n - (R + 1)).factorial : ℝ)) := by
              rw [hx_split, mul_pow]; ring
          _ ≤ (1 + x) ^ (R + 1) * ((C₉ * T * x) ^ (n - (R + 1)) / ((n - (R + 1)).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hx_le (by positivity)
      -- Reindex `k = n - (R + 1) ∈ Icc 1 nStar` and bound `∑_{k ≥ 1} (C₉ T x)^k / k! ≤ exp(C₉ T x) - 1`
      have hreidx : ∑ n ∈ (Finset.Icc 1 nStar).filter (fun n => ¬ n ≤ R + 1),
            (C₉ * T * x) ^ (n - (R + 1)) / ((n - (R + 1)).factorial : ℝ) ≤
          Real.exp (C₉ * T * x) - 1 := by
        have hinj : ∑ n ∈ (Finset.Icc 1 nStar).filter (fun n => ¬ n ≤ R + 1),
              (C₉ * T * x) ^ (n - (R + 1)) / ((n - (R + 1)).factorial : ℝ) =
            ∑ k ∈ ((Finset.Icc 1 nStar).filter (fun n => ¬ n ≤ R + 1)).image (fun n => n - (R + 1)),
              (C₉ * T * x) ^ k / (k.factorial : ℝ) := by
          symm
          apply Finset.sum_image
          intro n₁ hn₁ n₂ hn₂ hEq
          have h1 : R + 1 < n₁ := not_le.mp (Finset.mem_filter.mp hn₁).2
          have h2 : R + 1 < n₂ := not_le.mp (Finset.mem_filter.mp hn₂).2
          dsimp only at hEq
          omega
        rw [hinj]
        set K : Finset ℕ := ((Finset.Icc 1 nStar).filter (fun n => ¬ n ≤ R + 1)).image (fun n => n - (R + 1))
        have h0_not : 0 ∉ K := by
          intro h0
          obtain ⟨n, hn, hn0⟩ := Finset.mem_image.mp h0
          have : R + 1 < n := not_le.mp (Finset.mem_filter.mp hn).2
          omega
        have hsub : insert 0 K ⊆ Finset.range (nStar + 1) := by
          intro k hk
          rw [Finset.mem_range]
          rcases Finset.mem_insert.mp hk with rfl | hK
          · omega
          · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hK
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
            omega
        have hexp_ge : ∑ k ∈ insert 0 K, (C₉ * T * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (C₉ * T * x) := by
          calc ∑ k ∈ insert 0 K, (C₉ * T * x) ^ k / (k.factorial : ℝ)
              ≤ ∑ k ∈ Finset.range (nStar + 1), (C₉ * T * x) ^ k / (k.factorial : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ ≤ Real.exp (C₉ * T * x) := Real.sum_le_exp_of_nonneg (by positivity) (nStar + 1)
        rw [Finset.sum_insert h0_not] at hexp_ge
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp_ge
        linarith
      calc ∑ n ∈ (Finset.Icc 1 nStar).filter (fun n => ¬ n ≤ R + 1), x ^ n * walkLn R n (C₉ * T)
          ≤ ∑ n ∈ (Finset.Icc 1 nStar).filter (fun n => ¬ n ≤ R + 1),
              (1 + x) ^ (R + 1) * ((C₉ * T * x) ^ (n - (R + 1)) / ((n - (R + 1)).factorial : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (1 + x) ^ (R + 1) *
              ∑ n ∈ (Finset.Icc 1 nStar).filter (fun n => ¬ n ≤ R + 1),
                (C₉ * T * x) ^ (n - (R + 1)) / ((n - (R + 1)).factorial : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 + x) ^ (R + 1) * (Real.exp (C₉ * T * x) - 1) :=
            mul_le_mul_of_nonneg_left hreidx (pow_nonneg (by linarith) _)
    have hR1 : (1 : ℝ) ≤ (R : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have hexp_ge1 : 1 ≤ Real.exp (C₉ * T * x) := Real.one_le_exp (by positivity)
    have hB_le : (1 + x) ^ (R + 1) * (Real.exp (C₉ * T * x) - 1) ≤
        ((R : ℝ) + 1) * (1 + x) ^ (R + 1) * (Real.exp (C₉ * T * x) - 1) := by
      have hnn : 0 ≤ (1 + x) ^ (R + 1) * (Real.exp (C₉ * T * x) - 1) :=
        mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
      nlinarith
    linarith
  have h1 : (∑ n ∈ Finset.Icc 1 nStar,
      Real.exp (41 * (n : ℝ) / c) * extWeightB R C₈ C₉ A₀ L c T n) ≤ N ^ ε := by
    simp_rw [hrew]
    exact hsum_le.trans hsmall
  have h2 : (∑ n ∈ Finset.Icc 1 nStar, extWeightB R C₈ C₉ A₀ L c T n) ≤ N ^ ε := by
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) h1
    have hexp1 : 1 ≤ Real.exp (41 * (n : ℝ) / c) := Real.one_le_exp (by positivity)
    have hBnn := extWeightB_nonneg (c := c) R hC₈ hC₉ hA₀ hLpos.le hT n
    nlinarith
  have h3 : extWeightB R C₈ C₉ A₀ L c T nStar ≤ N ^ (-40 : ℝ) := by
    have hterm_le : Real.exp (41 * (nStar : ℝ) / c) * extWeightB R C₈ C₉ A₀ L c T nStar ≤ N ^ ε := by
      have hmem : nStar ∈ Finset.Icc 1 nStar := Finset.mem_Icc.mpr ⟨hnStar_pos, le_rfl⟩
      have hnn : ∀ n ∈ Finset.Icc 1 nStar,
          0 ≤ Real.exp (41 * (n : ℝ) / c) * extWeightB R C₈ C₉ A₀ L c T n := fun n _ =>
        mul_nonneg (Real.exp_pos _).le (extWeightB_nonneg (c := c) R hC₈ hC₉ hA₀ hLpos.le hT n)
      exact (Finset.single_le_sum hnn hmem).trans h1
    have h41 : 41 * L ≤ 41 * (nStar : ℝ) / c := by
      rw [le_div_iff₀ hc]; nlinarith
    have hN41 : N ^ (41 : ℝ) ≤ Real.exp (41 * (nStar : ℝ) / c) := by
      rw [Real.rpow_def_of_pos hNpos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hBnn := extWeightB_nonneg (c := c) R hC₈ hC₉ hA₀ hLpos.le hT nStar
    have hmul : N ^ (41 : ℝ) * extWeightB R C₈ C₉ A₀ L c T nStar ≤ N ^ ε :=
      (mul_le_mul_of_nonneg_right hN41 hBnn).trans hterm_le
    have hdiv : extWeightB R C₈ C₉ A₀ L c T nStar ≤ N ^ ε / N ^ (41 : ℝ) :=
      (le_div_iff₀' (Real.rpow_pos_of_pos hNpos _)).mpr hmul
    have hquot : N ^ ε / N ^ (41 : ℝ) = N ^ (ε - 41) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos, sub_eq_add_neg]
    rw [hquot] at hdiv
    exact hdiv.trans (Real.rpow_le_rpow_of_exponent_le hN.le (by linarith))
  exact ⟨h1, h2, h3⟩

/-! ### Part 3: Absorption step of Proposition `p:outside` (`eq:return`) -/

/-- Step 4 of Proposition `p:outside` (`eq:return`):
From the backward-expansion bounds
- `Y ≤ 1 + N^{1 + δ + 3ε} + N^{-15} * Y` (position expansion), and
- `R_ret ≤ N^{4ε - min(α, σ₀)} + N^{-15} * Y` (return integral expansion),
for `N` sufficiently large (`N ≥ 4`, `N^{1 + δ + 3ε} + 1 ≤ N^2 / 2`, `N^{4ε - min(α, σ₀)} + N^{-13} ≤ N^{-min(α, σ₀) / 2}`),
absorption yields `Y ≤ N^2` and `R_ret ≤ N^{-min(α, σ₀) / 2}`! -/
theorem proposition_3_2_outside_absorption
    {N δ ε α σ₀ Y R_ret : ℝ} (hN : 2 ≤ N) (hY_nn : 0 ≤ Y)
    (hpos_exp : Y ≤ 1 + N ^ (1 + δ + 3 * ε) + N ^ (-15 : ℝ) * Y)
    (hret_exp : R_ret ≤ N ^ (4 * ε - min α σ₀) + N ^ (-15 : ℝ) * Y)
    (hpos_small : 1 + N ^ (1 + δ + 3 * ε) ≤ N ^ (2 : ℝ) / 2)
    (hret_small : N ^ (4 * ε - min α σ₀) + N ^ (-13 : ℝ) ≤ N ^ (-min α σ₀ / 2)) :
    Y ≤ N ^ (2 : ℝ) ∧ R_ret ≤ N ^ (-min α σ₀ / 2) := by
  have hNpos : 0 < N := by linarith
  have hN15 : N ^ (-15 : ℝ) ≤ 1 / 2 := by
    have h1 : N ^ (-15 : ℝ) ≤ N ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : N ^ (-1 : ℝ) = N⁻¹ := Real.rpow_neg_one N
    have h3 : N⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  have hY_le : Y ≤ N ^ (2 : ℝ) := by
    have hmul : N ^ (-15 : ℝ) * Y ≤ (1 / 2) * Y := mul_le_mul_of_nonneg_right hN15 hY_nn
    linarith
  refine ⟨hY_le, ?_⟩
  have hN13 : N ^ (-15 : ℝ) * Y ≤ N ^ (-13 : ℝ) := by
    calc N ^ (-15 : ℝ) * Y ≤ N ^ (-15 : ℝ) * N ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left hY_le (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (-15 + 2 : ℝ) := (Real.rpow_add hNpos _ _).symm
      _ = N ^ (-13 : ℝ) := by norm_num
  linarith

end Section3
end CoulombR3
