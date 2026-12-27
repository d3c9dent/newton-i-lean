import Mathlib
import CoulombR3.Section3.Count

/-!
# Section 3.11: First Equality for the Graph Sums (`s:plain`)

Formalizes Lemma 3.13 (`l:chordfactor`, `eq:cancelA`) and Proposition 3.14 (`p:plain`)
(`Coulomb_R3_readable.tex`, lines 4038–4108):
- `lemma_3_13_chordfactor` (`l:chordfactor`): if `b(H) * ∏_{e ∈ H \ D} w_e = ∏_{e ∈ H \ D} min(w_e, N^ζ)`,
  then `b(H) * ∏_{e ∈ H \ D} w_e ≤ N^{ζ * #(H \ D)}`.
- `lemma_3_13_cancelA` (`eq:cancelA`): with a specified subgraph `A ⊆ H` and `D_A = D ∩ A`,
  the exact quotient identity
  `(b(H) * ∏_{e ∈ H \ D} w_e) / (b(A) * ∏_{e ∈ A} w_e) =
    (∏_{e ∈ H \ (D ∪ A)} min(w_e, N^ζ)) * (∏_{e ∈ D_A} w_e⁻¹)`.
- `proposition_3_14_plain` (`p:plain`): combining the three rank regimes (`g = 0`,
  `0 < g < K_h`, `K_h ≤ g < 5 K_*`) with Markov's inequality and a finite union bound
  shows `𝒫(∃ g < 5 K_*, Z_g = N^{t_g}) ≤ C_0 N^{-δ/2} + C_1 K_h N^{2 K_h / K_* - d_0/2} + C_2 (5 K_*) N^{-34}`.
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: Lemma `l:chordfactor` and `(eq:cancelA)` -/

/-- First assertion of Lemma `l:chordfactor`:
from the capped-product identity `bH * ∏_{e ∈ E_H \ E_D} w e = ∏_{e ∈ E_H \ E_D} min (w e) (N^ζ)`
(with `w e ≥ 0` and `N > 0`), we obtain `bH * ∏_{e ∈ E_H \ E_D} w e ≤ N^{ζ * #(E_H \ E_D)}`. -/
theorem lemma_3_13_chordfactor {ι : Type*}
    (E_H E_D : Finset ι) (w : ι → ℝ) {bH N ζ : ℝ}
    (hN : 0 < N)
    (hw_nn : ∀ e ∈ E_H \ E_D, 0 ≤ w e)
    (hcap : bH * (∏ e ∈ E_H \ E_D, w e) = ∏ e ∈ E_H \ E_D, min (w e) (N ^ ζ)) :
    bH * (∏ e ∈ E_H \ E_D, w e) ≤ N ^ (ζ * ((E_H \ E_D).card : ℝ)) := by
  rw [hcap]
  have hprod : ∀ S : Finset ι, (∀ e ∈ S, 0 ≤ w e) →
      (∏ e ∈ S, min (w e) (N ^ ζ)) ≤ ∏ _e ∈ S, N ^ ζ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hS_nn
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hs_nn : 0 ≤ ∏ e ∈ s, min (w e) (N ^ ζ) :=
        Finset.prod_nonneg fun e he =>
          le_min (hS_nn e (Finset.mem_insert_of_mem he)) (Real.rpow_nonneg (le_of_lt hN) ζ)
      have ih' := ih (fun e he => hS_nn e (Finset.mem_insert_of_mem he))
      exact mul_le_mul (min_le_right _ _) ih' hs_nn (Real.rpow_nonneg (le_of_lt hN) ζ)
  calc ∏ e ∈ E_H \ E_D, min (w e) (N ^ ζ)
      ≤ ∏ _e ∈ E_H \ E_D, N ^ ζ := hprod (E_H \ E_D) hw_nn
    _ = (N ^ ζ) ^ (E_H \ E_D).card := Finset.prod_const _
    _ = N ^ (ζ * ((E_H \ E_D).card : ℝ)) := by
        rw [← Real.rpow_natCast (N ^ ζ) _, ← Real.rpow_mul (le_of_lt hN)]

/-- Second assertion of Lemma `l:chordfactor` (`eq:cancelA`):
If `E_A ⊆ E_H`, `E_DA = E_D ∩ E_A`, `w e > 0` on `E_A`, and both `H` and `A` satisfy the
capped-product identity on their respective chord sets `E_H \ E_D` and `E_A \ E_DA`, then
`(bH * ∏_{e ∈ E_H \ E_D} w e) / (bA * ∏_{e ∈ E_A} w e) =
  (∏_{e ∈ E_H \ (E_D ∪ E_A)} min (w e) (N^ζ)) * (∏_{e ∈ E_DA} (w e)⁻¹)`. -/
theorem lemma_3_13_cancelA {ι : Type*}
    (E_H E_D E_A : Finset ι) (w : ι → ℝ) {bH bA N ζ : ℝ}
    (hN : 0 < N)
    (hA_sub : E_A ⊆ E_H)
    (hw_pos : ∀ e ∈ E_A, 0 < w e)
    (hcapH : bH * (∏ e ∈ E_H \ E_D, w e) = ∏ e ∈ E_H \ E_D, min (w e) (N ^ ζ))
    (hcapA : bA * (∏ e ∈ E_A \ (E_D ∩ E_A), w e) =
      ∏ e ∈ E_A \ (E_D ∩ E_A), min (w e) (N ^ ζ)) :
    (bH * (∏ e ∈ E_H \ E_D, w e)) / (bA * (∏ e ∈ E_A, w e)) =
      (∏ e ∈ E_H \ (E_D ∪ E_A), min (w e) (N ^ ζ)) * (∏ e ∈ E_D ∩ E_A, (w e)⁻¹) := by
  -- Split `E_A = (E_A \ (E_D ∩ E_A)) ∪ (E_D ∩ E_A)`
  have hA_split : E_A = (E_A \ (E_D ∩ E_A)) ∪ (E_D ∩ E_A) := by
    ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hA_disj : Disjoint (E_A \ (E_D ∩ E_A)) (E_D ∩ E_A) := Finset.sdiff_disjoint
  -- Split `E_H \ E_D = (E_H \ (E_D ∪ E_A)) ∪ (E_A \ (E_D ∩ E_A))`
  have hH_split : E_H \ E_D = (E_H \ (E_D ∪ E_A)) ∪ (E_A \ (E_D ∩ E_A)) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro ⟨heH, heD⟩
      by_cases heA : e ∈ E_A
      · right; exact ⟨heA, fun h => heD h.1⟩
      · left; exact ⟨heH, fun h => h.elim heD heA⟩
    · rintro (⟨heH, hnot⟩ | ⟨heA, hnot⟩)
      · exact ⟨heH, fun heD => hnot (Or.inl heD)⟩
      · exact ⟨hA_sub heA, fun heD => hnot ⟨heD, heA⟩⟩
  have hH_disj : Disjoint (E_H \ (E_D ∪ E_A)) (E_A \ (E_D ∩ E_A)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at he1 he2
    exact he1.2 (Or.inr he2.1)
  have hdenom_eq : bA * (∏ e ∈ E_A, w e) =
      (∏ e ∈ E_A \ (E_D ∩ E_A), min (w e) (N ^ ζ)) * (∏ e ∈ E_D ∩ E_A, w e) := by
    conv_lhs => rw [hA_split, Finset.prod_union hA_disj, ← mul_assoc, hcapA]
  have hnum_eq : bH * (∏ e ∈ E_H \ E_D, w e) =
      (∏ e ∈ E_H \ (E_D ∪ E_A), min (w e) (N ^ ζ)) *
      (∏ e ∈ E_A \ (E_D ∩ E_A), min (w e) (N ^ ζ)) := by
    rw [hcapH, hH_split, Finset.prod_union hH_disj]
  have hcap_pos : 0 < ∏ e ∈ E_A \ (E_D ∩ E_A), min (w e) (N ^ ζ) :=
    Finset.prod_pos fun e he => lt_min (hw_pos e (Finset.mem_sdiff.mp he).1) (Real.rpow_pos_of_pos hN ζ)
  have hDA_pos : 0 < ∏ e ∈ E_D ∩ E_A, w e :=
    Finset.prod_pos fun e he => hw_pos e (Finset.mem_inter.mp he).2
  rw [hnum_eq, hdenom_eq, Finset.prod_inv_distrib]
  field_simp [ne_of_gt hcap_pos, ne_of_gt hDA_pos]

/-! ### Part 2: Proposition `p:plain` — First equality probability bound -/

/-- Proposition `p:plain` (Markov + union bound across the three rank regimes):
Suppose `prob g ≤ 2 * expSum g / N^{t g}` for `g < 5 K_*`, where:
- for `g = 0`: `expSum 0 ≤ C₀ N^{1 + δ / 2}` and `t 0 = 1 + δ`;
- for `0 < g < K_h`: `expSum g ≤ C₁ N^{1 - d₀ / 2}` and `t g ≥ 1 - 2 K_h / K_*`;
- for `K_h ≤ g < 5 K_*`: `expSum g ≤ C₂ N^{-35}` and `t g ≥ -1 / 10`.
Then the union bound satisfies
`∑_{g < 5 K_*} prob g ≤ 2 C₀ N^{-δ/2} + 2 C₁ K_h N^{2 K_h / K_* - d₀/2} + 2 C₂ (5 K_*) N^{-349/10}`. -/
theorem proposition_3_14_plain
    {K_h K_star : ℕ} (prob expSum t : ℕ → ℝ)
    {N δ d₀ C₀ C₁ C₂ : ℝ}
    (hN : 1 ≤ N) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hmarkov : ∀ g < 5 * K_star, prob g ≤ 2 * expSum g / N ^ (t g))
    (h0_E : expSum 0 ≤ C₀ * N ^ (1 + δ / 2))
    (h0_t : 1 + δ ≤ t 0)
    (hmid_E : ∀ g, 0 < g → g < K_h → expSum g ≤ C₁ * N ^ (1 - d₀ / 2))
    (hmid_t : ∀ g, 0 < g → g < K_h → 1 - 2 * (K_h : ℝ) / (K_star : ℝ) ≤ t g)
    (hhi_E : ∀ g, K_h ≤ g → g < 5 * K_star → expSum g ≤ C₂ * N ^ (-35 : ℝ))
    (hhi_t : ∀ g, K_h ≤ g → g < 5 * K_star → -(1 / 10 : ℝ) ≤ t g) :
    (∑ g ∈ Finset.range (5 * K_star), prob g) ≤
      2 * C₀ * N ^ (-δ / 2) +
      2 * C₁ * (K_h : ℝ) * N ^ (2 * (K_h : ℝ) / (K_star : ℝ) - d₀ / 2) +
      2 * C₂ * (5 * K_star : ℝ) * N ^ (-(349 / 10 : ℝ)) := by
  have hN_pos : 0 < N := by linarith
  have hterm : ∀ g ∈ Finset.range (5 * K_star),
      prob g ≤
        (if g = 0 then 2 * C₀ * N ^ (-δ / 2) else 0) +
        (if 0 < g ∧ g < K_h then 2 * C₁ * N ^ (2 * (K_h : ℝ) / (K_star : ℝ) - d₀ / 2) else 0) +
        (if K_h ≤ g then 2 * C₂ * N ^ (-(349 / 10 : ℝ)) else 0) := by
    intro g hg
    have hg_lt : g < 5 * K_star := Finset.mem_range.mp hg
    have hm := hmarkov g hg_lt
    have hNt_pos : 0 < N ^ (t g) := Real.rpow_pos_of_pos hN_pos _
    by_cases hg0 : g = 0
    · subst hg0
      have h0_nn : 0 ≤ 2 * C₁ * N ^ (2 * (K_h : ℝ) / (K_star : ℝ) - d₀ / 2) := by positivity
      have h2_nn : 0 ≤ 2 * C₂ * N ^ (-(349 / 10 : ℝ)) := by positivity
      have hb : 2 * expSum 0 / N ^ (t 0) ≤ 2 * C₀ * N ^ (-δ / 2) := by
        have h1 : 2 * expSum 0 ≤ 2 * C₀ * N ^ (1 + δ / 2) := by linarith
        have h2 : N ^ (1 + δ) ≤ N ^ (t 0) := Real.rpow_le_rpow_of_exponent_le hN h0_t
        have h3 : 2 * expSum 0 / N ^ (t 0) ≤ (2 * C₀ * N ^ (1 + δ / 2)) / N ^ (1 + δ) := by
          calc 2 * expSum 0 / N ^ (t 0)
              ≤ (2 * C₀ * N ^ (1 + δ / 2)) / N ^ (t 0) :=
                div_le_div_of_nonneg_right h1 (le_of_lt hNt_pos)
            _ ≤ (2 * C₀ * N ^ (1 + δ / 2)) / N ^ (1 + δ) :=
                div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN_pos _) h2
        have h4 : (2 * C₀ * N ^ (1 + δ / 2)) / N ^ (1 + δ) = 2 * C₀ * N ^ (-δ / 2) := by
          rw [mul_div_assoc, ← Real.rpow_sub hN_pos]; congr 2; ring
        linarith
      simp only [↓reduceIte, lt_self_iff_false, false_and, add_zero]
      split_ifs <;> linarith
    · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
      by_cases hmid : g < K_h
      · have hnot_hi : ¬ K_h ≤ g := not_le.mpr hmid
        simp only [hg0, ↓reduceIte, hg_pos, hmid, and_self, hnot_hi, zero_add, add_zero]
        have h1 : 2 * expSum g ≤ 2 * C₁ * N ^ (1 - d₀ / 2) := by linarith [hmid_E g hg_pos hmid]
        have h2 : N ^ (1 - 2 * (K_h : ℝ) / (K_star : ℝ)) ≤ N ^ (t g) :=
          Real.rpow_le_rpow_of_exponent_le hN (hmid_t g hg_pos hmid)
        have h3 : 2 * expSum g / N ^ (t g) ≤
            (2 * C₁ * N ^ (1 - d₀ / 2)) / N ^ (1 - 2 * (K_h : ℝ) / (K_star : ℝ)) := by
          calc 2 * expSum g / N ^ (t g)
              ≤ (2 * C₁ * N ^ (1 - d₀ / 2)) / N ^ (t g) :=
                div_le_div_of_nonneg_right h1 (le_of_lt hNt_pos)
            _ ≤ (2 * C₁ * N ^ (1 - d₀ / 2)) / N ^ (1 - 2 * (K_h : ℝ) / (K_star : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN_pos _) h2
        have h4 : (2 * C₁ * N ^ (1 - d₀ / 2)) / N ^ (1 - 2 * (K_h : ℝ) / (K_star : ℝ)) =
            2 * C₁ * N ^ (2 * (K_h : ℝ) / (K_star : ℝ) - d₀ / 2) := by
          rw [mul_div_assoc, ← Real.rpow_sub hN_pos]; congr 2; ring
        linarith
      · have hhi : K_h ≤ g := Nat.le_of_not_lt hmid
        simp only [hg0, ↓reduceIte, hmid, and_false, hhi, zero_add]
        have h1 : 2 * expSum g ≤ 2 * C₂ * N ^ (-35 : ℝ) := by linarith [hhi_E g hhi hg_lt]
        have h2 : N ^ (-(1 / 10 : ℝ)) ≤ N ^ (t g) :=
          Real.rpow_le_rpow_of_exponent_le hN (hhi_t g hhi hg_lt)
        have h3 : 2 * expSum g / N ^ (t g) ≤
            (2 * C₂ * N ^ (-35 : ℝ)) / N ^ (-(1 / 10 : ℝ)) := by
          calc 2 * expSum g / N ^ (t g)
              ≤ (2 * C₂ * N ^ (-35 : ℝ)) / N ^ (t g) :=
                div_le_div_of_nonneg_right h1 (le_of_lt hNt_pos)
            _ ≤ (2 * C₂ * N ^ (-35 : ℝ)) / N ^ (-(1 / 10 : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN_pos _) h2
        have h4 : (2 * C₂ * N ^ (-35 : ℝ)) / N ^ (-(1 / 10 : ℝ)) =
            2 * C₂ * N ^ (-(349 / 10 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_sub hN_pos]; congr 2; norm_num
        linarith
  calc ∑ g ∈ Finset.range (5 * K_star), prob g
      ≤ (∑ g ∈ Finset.range (5 * K_star), if g = 0 then 2 * C₀ * N ^ (-δ / 2) else 0) +
        (∑ g ∈ Finset.range (5 * K_star),
          if 0 < g ∧ g < K_h then 2 * C₁ * N ^ (2 * (K_h : ℝ) / (K_star : ℝ) - d₀ / 2) else 0) +
        (∑ g ∈ Finset.range (5 * K_star),
          if K_h ≤ g then 2 * C₂ * N ^ (-(349 / 10 : ℝ)) else 0) := by
        simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum hterm
    _ ≤ 2 * C₀ * N ^ (-δ / 2) +
        2 * C₁ * (K_h : ℝ) * N ^ (2 * (K_h : ℝ) / (K_star : ℝ) - d₀ / 2) +
        2 * C₂ * (5 * K_star : ℝ) * N ^ (-(349 / 10 : ℝ)) := by
        have hS0 : (∑ g ∈ Finset.range (5 * K_star), if g = 0 then 2 * C₀ * N ^ (-δ / 2) else 0)
            ≤ 2 * C₀ * N ^ (-δ / 2) := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> [exact le_rfl; positivity]
        have hS1 : (∑ g ∈ Finset.range (5 * K_star),
            if 0 < g ∧ g < K_h then 2 * C₁ * N ^ (2 * (K_h : ℝ) / (K_star : ℝ) - d₀ / 2) else 0)
            ≤ 2 * C₁ * (K_h : ℝ) * N ^ (2 * (K_h : ℝ) / (K_star : ℝ) - d₀ / 2) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.range (5 * K_star)).filter (fun g => 0 < g ∧ g < K_h)).card ≤ K_h := by
            calc ((Finset.range (5 * K_star)).filter (fun g => 0 < g ∧ g < K_h)).card
                ≤ (Finset.range K_h).card := Finset.card_le_card fun g hg => by
                  simp only [Finset.mem_filter, Finset.mem_range] at hg ⊢; exact hg.2.2
              _ = K_h := Finset.card_range K_h
          have hcard' : (((Finset.range (5 * K_star)).filter (fun g => 0 < g ∧ g < K_h)).card : ℝ) ≤ (K_h : ℝ) :=
            Nat.cast_le.mpr hcard
          have hnn : 0 ≤ 2 * C₁ * N ^ (2 * (K_h : ℝ) / (K_star : ℝ) - d₀ / 2) := by positivity
          calc (((Finset.range (5 * K_star)).filter (fun g => 0 < g ∧ g < K_h)).card : ℝ) *
                (2 * C₁ * N ^ (2 * (K_h : ℝ) / (K_star : ℝ) - d₀ / 2))
              ≤ (K_h : ℝ) * (2 * C₁ * N ^ (2 * (K_h : ℝ) / (K_star : ℝ) - d₀ / 2)) :=
                mul_le_mul_of_nonneg_right hcard' hnn
            _ = 2 * C₁ * (K_h : ℝ) * N ^ (2 * (K_h : ℝ) / (K_star : ℝ) - d₀ / 2) := by ring
        have hS2 : (∑ g ∈ Finset.range (5 * K_star),
            if K_h ≤ g then 2 * C₂ * N ^ (-(349 / 10 : ℝ)) else 0)
            ≤ 2 * C₂ * (5 * K_star : ℝ) * N ^ (-(349 / 10 : ℝ)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.range (5 * K_star)).filter (fun g => K_h ≤ g)).card ≤ 5 * K_star := by
            calc ((Finset.range (5 * K_star)).filter (fun g => K_h ≤ g)).card
                ≤ (Finset.range (5 * K_star)).card := Finset.card_filter_le _ _
              _ = 5 * K_star := Finset.card_range _
          have hcard' : (((Finset.range (5 * K_star)).filter (fun g => K_h ≤ g)).card : ℝ) ≤ (5 * K_star : ℝ) := by
            exact_mod_cast hcard
          have hnn : 0 ≤ 2 * C₂ * N ^ (-(349 / 10 : ℝ)) := by positivity
          calc (((Finset.range (5 * K_star)).filter (fun g => K_h ≤ g)).card : ℝ) *
                (2 * C₂ * N ^ (-(349 / 10 : ℝ)))
              ≤ (5 * K_star : ℝ) * (2 * C₂ * N ^ (-(349 / 10 : ℝ))) :=
                mul_le_mul_of_nonneg_right hcard' hnn
            _ = 2 * C₂ * (5 * K_star : ℝ) * N ^ (-(349 / 10 : ℝ)) := by ring
        linarith

end Section3
end CoulombR3
