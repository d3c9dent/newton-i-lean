import Mathlib
import CoulombR3.Section2.Terminal
import CoulombR3.Section2.Sync

/-!
# Section 3.1: Chronological Products of Force Differences (`s:words`)

Formalizes the core inequalities and lemmas of Section 3.1 (`Coulomb_R3_readable.tex`,
lines 2809–2896):
- `mul_le_add_mul_min`: `a * b ≤ (a + b) * min a b` for `0 ≤ a, b`.
- `orderedGapProd` and `lagword_prod_le` (`eq:lagword`): deleting non-kept occurrences from a
  monotone list of times yields
  `∏_{j=1}^{l-1} |t_{j+1} - t_j| ≤ (∏_{p=1}^{n-1} d_p) * ∏_{j not kept} 2 |t_j - τ_{e_j}^*|`.
- `extra_occurrences_exp_bound`: exponential summation rule
  `∏_{e ∈ D} exp (4 z_e m_e) ≤ (exp (4 C))^n` when `z_e m_e ≤ C`.
- `walkJn`, `walkLn`, `walkLn_le_pow_div_factorial`, and `prod_remaining_gaps_le_walkLn`:
  `J_n = n - 1 - R`, `L_n(t) = (t / J_n)^{J_n}`, `L_n(t) ≤ t^{J_n} / J_n!`, and AM–GM on the
  remaining `J_n` gaps.
- `chronological_stamp_variation_le` and `lemma_3_1_walkshape` (`l:walkshape`): stamp variation
  bound `u(D) ≤ C_{R, M}` for walk supports of cycle rank `≤ R` with `≤ M` repeated regular edges.
- `lemma_3_1_walkintegral_gaps` and `lemma_3_1_walkintegral_cs` (`l:walkintegral`, `eq:wordbound`):
  kept-gap product bound via `l:lags` + AM–GM and Cauchy–Schwarz separation of the two copies.
-/

open scoped BigOperators

namespace CoulombR3
namespace Section3

open CoulombR3.Section2

/-! ### Part 1: Gap deletion inequality `(eq:lagword)` -/

/-- Elementary interior deletion inequality: for `a, b ≥ 0`, `a * b ≤ (a + b) * min a b`. -/
lemma mul_le_add_mul_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ (a + b) * min a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]; nlinarith
  · rw [min_eq_right hba]; nlinarith

/-- Product of successive absolute gaps `∏_{j=0}^{l-2} |t_{j+1} - t_j|` of a list of times. -/
def orderedGapProd : List ℝ → ℝ
  | [] => 1
  | [_] => 1
  | a :: b :: rest => |b - a| * orderedGapProd (b :: rest)

lemma orderedGapProd_nonneg (L : List ℝ) : 0 ≤ orderedGapProd L := by
  match L with
  | [] => simp [orderedGapProd]
  | [_] => simp [orderedGapProd]
  | a :: b :: rest =>
    unfold orderedGapProd
    exact mul_nonneg (abs_nonneg _) (orderedGapProd_nonneg (b :: rest))

/-- For a sorted list `L = L₁ ++ x :: L₂`, if some element `y ∈ L₁ ++ L₂` satisfies `|y - τ| ≤ |x - τ|`,
then deleting `x` satisfies `orderedGapProd (L₁ ++ x :: L₂) ≤ 2 * |x - τ| * orderedGapProd (L₁ ++ L₂)`. -/
theorem orderedGapProd_delete_one_le {L₁ L₂ : List ℝ} {x y τ : ℝ}
    (hsort : (L₁ ++ x :: L₂).Pairwise (· ≤ ·))
    (hy : y ∈ L₁ ++ L₂) (hnear : |y - τ| ≤ |x - τ|) :
    orderedGapProd (L₁ ++ x :: L₂) ≤ 2 * |x - τ| * orderedGapProd (L₁ ++ L₂) := by
  have hxy : |x - y| ≤ 2 * |x - τ| := by
    have h1 : x - y = (x - τ) + (τ - y) := by ring
    rw [h1]
    calc |(x - τ) + (τ - y)| ≤ |x - τ| + |τ - y| := abs_add_le _ _
      _ = |x - τ| + |y - τ| := by rw [abs_sub_comm τ y]
      _ ≤ 2 * |x - τ| := by linarith
  induction L₁ generalizing y with
  | nil =>
    cases L₂ with
    | nil => simp at hy
    | cons b rest =>
      simp only [List.nil_append, orderedGapProd]
      simp only [List.nil_append, List.mem_cons] at hy
      have hxb : x ≤ b := (List.pairwise_cons.mp hsort).1 b (List.mem_cons_self ..)
      have hby : b ≤ y := by
        rcases hy with rfl | hrest
        · exact le_rfl
        · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 y hrest
      have hgap : |b - x| ≤ |x - y| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hxb), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hxb.trans hby))]
        linarith
      exact mul_le_mul_of_nonneg_right (hgap.trans hxy) (orderedGapProd_nonneg (b :: rest))
  | cons a rest ih =>
    cases rest with
    | nil =>
      -- `L₁ = [a]`
      cases L₂ with
      | nil =>
        simp only [List.cons_append, List.nil_append, orderedGapProd, mul_one]
        simp only [List.cons_append, List.nil_append, List.mem_singleton] at hy
        subst hy
        exact hxy
      | cons b rest₂ =>
        -- Interior deletion: `[a, x, b] ++ rest₂`
        simp only [List.cons_append, List.nil_append, orderedGapProd]
        have hax : a ≤ x := (List.pairwise_cons.mp hsort).1 x (List.mem_cons_self ..)
        have hxb : x ≤ b := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 b (List.mem_cons_self ..)
        have hmin : min (x - a) (b - x) ≤ |x - y| := by
          simp only [List.cons_append, List.nil_append, List.mem_cons] at hy
          rcases hy with rfl | rfl | hrest₂
          · exact (min_le_left _ _).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hax)])
          · exact (min_le_right _ _).trans (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxb)])
          · have hby : b ≤ y :=
              (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2).1 y hrest₂
            exact (min_le_right _ _).trans (by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hxb.trans hby))]; linarith)
        have hmul := mul_le_add_mul_min (sub_nonneg.mpr hax) (sub_nonneg.mpr hxb)
        have hba : |b - a| = (x - a) + (b - x) := by
          rw [abs_of_nonneg (sub_nonneg.mpr (hax.trans hxb))]; ring
        have hxa : |x - a| = x - a := abs_of_nonneg (sub_nonneg.mpr hax)
        have hbx : |b - x| = b - x := abs_of_nonneg (sub_nonneg.mpr hxb)
        have hcore : |x - a| * |b - x| ≤ 2 * |x - τ| * |b - a| := by
          rw [hxa, hbx, hba]
          calc (x - a) * (b - x) ≤ ((x - a) + (b - x)) * min (x - a) (b - x) := hmul
            _ ≤ ((x - a) + (b - x)) * (2 * |x - τ|) :=
                mul_le_mul_of_nonneg_left (hmin.trans hxy) (by linarith)
            _ = 2 * |x - τ| * ((x - a) + (b - x)) := by ring
        calc |x - a| * (|b - x| * orderedGapProd (b :: rest₂))
            = (|x - a| * |b - x|) * orderedGapProd (b :: rest₂) := by ring
          _ ≤ (2 * |x - τ| * |b - a|) * orderedGapProd (b :: rest₂) :=
              mul_le_mul_of_nonneg_right hcore (orderedGapProd_nonneg _)
          _ = 2 * |x - τ| * (|b - a| * orderedGapProd (b :: rest₂)) := by ring
    | cons a' rest' =>
      -- `L₁ = a :: a' :: rest'`: head gap `|a' - a|` is untouched on both sides!
      have hsort_tail : ((a' :: rest') ++ x :: L₂).Pairwise (· ≤ ·) :=
        (List.pairwise_cons.mp hsort).2
      have hhead_eq : ∀ R : List ℝ, orderedGapProd (a :: a' :: R) = |a' - a| * orderedGapProd (a' :: R) :=
        fun _ => rfl
      simp only [List.cons_append]
      rw [hhead_eq, hhead_eq]
      -- If `y = a`, then `a ≤ a' ≤ x`, so `|x - a'| ≤ |x - a| ≤ 2 |x - τ|` and we can use `a'` as `y`?
      -- Even simpler: if `y = a`, `a' ∈ (a' :: rest') ++ L₂`? Wait: `|a' - τ|` might be larger than `|x - τ|`?
      -- No! `a ≤ a' ≤ x` means `a'` lies BETWEEN `a` and `x`, so `|a' - τ| ≤ max(|a - τ|, |x - τ|) = |x - τ|`!!
      have hy' : ∃ y' ∈ (a' :: rest') ++ L₂, |y' - τ| ≤ |x - τ| := by
        simp only [List.cons_append, List.mem_cons] at hy
        rcases hy with hya | hrest
        · refine ⟨a', List.mem_cons_self .., ?_⟩
          have haa' : a ≤ a' := (List.pairwise_cons.mp hsort).1 a' (List.mem_cons_self ..)
          have ha'x : a' ≤ x := (List.pairwise_cons.mp hsort_tail).1 x (by simp)
          rw [hya] at hnear
          rw [abs_le] at hnear ⊢
          have hx_abs := le_abs_self (x - τ)
          have hx_neg := neg_abs_le (x - τ)
          constructor <;> linarith
        · exact ⟨y, List.mem_cons.mpr hrest, hnear⟩
      obtain ⟨y', hy'_mem, hy'_near⟩ := hy'
      have hxy' : |x - y'| ≤ 2 * |x - τ| := by
        have h1 : x - y' = (x - τ) + (τ - y') := by ring
        rw [h1]
        calc |(x - τ) + (τ - y')| ≤ |x - τ| + |τ - y'| := abs_add_le _ _
          _ = |x - τ| + |y' - τ| := by rw [abs_sub_comm τ y']
          _ ≤ 2 * |x - τ| := by linarith
      have hstep := ih hsort_tail hy'_mem hy'_near hxy'
      calc |a' - a| * orderedGapProd (a' :: (rest' ++ x :: L₂))
          ≤ |a' - a| * (2 * |x - τ| * orderedGapProd (a' :: (rest' ++ L₂))) :=
            mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
        _ = 2 * |x - τ| * (|a' - a| * orderedGapProd (a' :: (rest' ++ L₂))) := by ring

/-- Equation `(eq:lagword)` of Section 3.1:
Given a sorted list of tagged times `L : List (ℝ × E × Bool)` where the `Bool` flag marks kept
occurrences, if every non-kept occurrence `(t, e, false)` has a kept occurrence `(t', e, true)`
of the same edge `e` with `|t' - τ e| ≤ |t - τ e|`, then
`orderedGapProd (L.map Prod.fst) ≤ orderedGapProd (kept.map Prod.fst) * ∏_{non-kept} 2 |t - τ e|`. -/
theorem lagword_prod_le {E : Type*} (τ : E → ℝ) :
    ∀ (L : List (ℝ × E × Bool)),
      (L.map Prod.fst).Pairwise (· ≤ ·) →
      (∀ p ∈ L, p.2.2 = false → ∃ q ∈ L, q.2.1 = p.2.1 ∧ q.2.2 = true ∧ |q.1 - τ p.2.1| ≤ |p.1 - τ p.2.1|) →
      orderedGapProd (L.map Prod.fst) ≤
        orderedGapProd ((L.filter fun p => p.2.2).map Prod.fst) *
          ((L.filter fun p => !p.2.2).map fun p => 2 * |p.1 - τ p.2.1|).prod := by
  intro L
  -- Strong induction on the number of `false` elements in `L`
  induction hn : (L.filter fun p => !p.2.2).length generalizing L with
  | zero =>
    intro _ _
    have hall : ∀ p ∈ L, p.2.2 = true := by
      intro p hp
      by_contra hfalse
      have hf : (!p.2.2) = true := by cases h : p.2.2 <;> simp_all
      have hmem : p ∈ L.filter (fun p => !p.2.2) := List.mem_filter.mpr ⟨hp, hf⟩
      have hpos : 0 < (L.filter fun p => !p.2.2).length := List.length_pos_of_mem hmem
      omega
    have hflt_t : L.filter (fun p => p.2.2) = L := List.filter_eq_self.mpr hall
    have hflt_f : L.filter (fun p => !p.2.2) = [] := List.eq_nil_of_length_eq_zero hn
    rw [hflt_t, hflt_f]
    simp
  | succ k ih =>
    intro hsort hnear
    -- Pick a non-kept element `p ∈ L` and split `L = A ++ p :: B`
    have hne : (L.filter fun p => !p.2.2) ≠ [] := by
      intro hnil; simp [hnil] at hn
    obtain ⟨p, hp_flt⟩ := List.exists_mem_of_ne_nil _ hne
    have hp_mem : p ∈ L := (List.mem_filter.mp hp_flt).1
    have hp_false : p.2.2 = false := by
      have h := (List.mem_filter.mp hp_flt).2
      cases hb : p.2.2 <;> simp_all
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hp_mem
    -- Witness `q ∈ A ++ B` with `q.2.2 = true` and `|q.1 - τ p.2.1| ≤ |p.1 - τ p.2.1|`
    obtain ⟨q, hq_mem, hq_e, hq_true, hq_near⟩ := hnear p (by simp) hp_false
    have hq_AB : q ∈ A ++ B := by
      simp only [List.mem_append, List.mem_cons] at hq_mem ⊢
      rcases hq_mem with hA | rfl | hB
      · exact Or.inl hA
      · rw [hp_false] at hq_true; exact absurd hq_true (by decide)
      · exact Or.inr hB
    -- One-step deletion inequality
    have hstep1 : orderedGapProd ((A ++ p :: B).map Prod.fst) ≤
        2 * |p.1 - τ p.2.1| * orderedGapProd ((A ++ B).map Prod.fst) := by
      rw [List.map_append, List.map_cons]
      have hsort' : (A.map Prod.fst ++ p.1 :: B.map Prod.fst).Pairwise (· ≤ ·) := by
        simpa [List.map_append, List.map_cons] using hsort
      have hq_map : q.1 ∈ A.map Prod.fst ++ B.map Prod.fst := by
        rw [← List.map_append]
        exact List.mem_map_of_mem hq_AB
      simpa [List.map_append] using orderedGapProd_delete_one_le hsort' hq_map hq_near
    -- Apply IH to `A ++ B`
    have hlen_AB : ((A ++ B).filter fun r => !r.2.2).length = k := by
      simp only [List.filter_append, List.filter_cons, hp_false, Bool.not_false, ↓reduceIte,
        List.length_append, List.length_cons] at hn ⊢
      omega
    have hsort_AB : ((A ++ B).map Prod.fst).Pairwise (· ≤ ·) := by
      have hsub : ((A ++ B).map Prod.fst).Sublist ((A ++ p :: B).map Prod.fst) := by
        simp only [List.map_append, List.map_cons]
        exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
      exact hsort.sublist hsub
    have hnear_AB : ∀ r ∈ A ++ B, r.2.2 = false →
        ∃ q' ∈ A ++ B, q'.2.1 = r.2.1 ∧ q'.2.2 = true ∧ |q'.1 - τ r.2.1| ≤ |r.1 - τ r.2.1| := by
      intro r hr hr_false
      have hr_full : r ∈ A ++ p :: B := by
        simp only [List.mem_append, List.mem_cons] at hr ⊢
        tauto
      obtain ⟨q', hq'_mem, hq'_e, hq'_true, hq'_near⟩ := hnear r hr_full hr_false
      refine ⟨q', ?_, hq'_e, hq'_true, hq'_near⟩
      simp only [List.mem_append, List.mem_cons] at hq'_mem ⊢
      rcases hq'_mem with hA | rfl | hB
      · exact Or.inl hA
      · rw [hp_false] at hq'_true; exact absurd hq'_true (by decide)
      · exact Or.inr hB
    have hih := ih (A ++ B) hlen_AB hsort_AB hnear_AB
    -- Relate the `filter`s on `A ++ p :: B` and `A ++ B`
    have hflt_t_eq : (A ++ p :: B).filter (fun r => r.2.2) = (A ++ B).filter (fun r => r.2.2) := by
      simp [List.filter_append, hp_false]
    have hflt_f_prod :
        (((A ++ p :: B).filter fun r => !r.2.2).map fun r => 2 * |r.1 - τ r.2.1|).prod =
        2 * |p.1 - τ p.2.1| *
          (((A ++ B).filter fun r => !r.2.2).map fun r => 2 * |r.1 - τ r.2.1|).prod := by
      simp only [List.filter_append, List.filter_cons, hp_false, Bool.not_false, ↓reduceIte,
        List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      ring
    rw [hflt_t_eq, hflt_f_prod]
    calc orderedGapProd ((A ++ p :: B).map Prod.fst)
        ≤ 2 * |p.1 - τ p.2.1| * orderedGapProd ((A ++ B).map Prod.fst) := hstep1
      _ ≤ 2 * |p.1 - τ p.2.1| *
          (orderedGapProd (((A ++ B).filter fun r => r.2.2).map Prod.fst) *
            (((A ++ B).filter fun r => !r.2.2).map fun r => 2 * |r.1 - τ r.2.1|).prod) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ = orderedGapProd (((A ++ B).filter fun r => r.2.2).map Prod.fst) *
          (2 * |p.1 - τ p.2.1| *
            (((A ++ B).filter fun r => !r.2.2).map fun r => 2 * |r.1 - τ r.2.1|).prod) := by ring

/-! ### Part 2: Exponential summation rule and `L_n(t)` factorial / AM-GM bounds -/

/-- Exponential summation rule for extra occurrences on each edge `e ∈ D`:
`∏_{e ∈ D} exp (4 * z e * m e) = exp (4 * ∑_{e ∈ D} z e * m e) ≤ (exp (4 * C)) ^ D.card`
whenever `z e * m e ≤ C` for all `e ∈ D`. -/
theorem extra_occurrences_exp_bound {E : Type*} (D : Finset E) (z m : E → ℝ) {C : ℝ}
    (hzm : ∀ e ∈ D, z e * m e ≤ C) :
    ∏ e ∈ D, Real.exp (4 * z e * m e) ≤ Real.exp (4 * C) ^ D.card := by
  rw [← Real.exp_sum, ← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  calc ∑ e ∈ D, 4 * z e * m e
      ≤ ∑ _e ∈ D, (4 * C) := Finset.sum_le_sum fun e he => by linarith [hzm e he]
    _ = (D.card : ℝ) * (4 * C) := by simp

/-- Remaining-gap count `J_n = max(0, n - 1 - R)` (in `ℕ`, truncated subtraction `n - 1 - R`). -/
def walkJn (R n : ℕ) : ℕ := n - 1 - R

/-- Factorial-like gap factor `L_n(t) = (t / J_n)^{J_n}` (with `L_n(t) = 1` when `J_n = 0`). -/
noncomputable def walkLn (R n : ℕ) (t : ℝ) : ℝ :=
  if walkJn R n = 0 then 1 else (t / (walkJn R n : ℝ)) ^ walkJn R n

lemma walkLn_nonneg (R n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ walkLn R n t := by
  unfold walkLn
  split_ifs
  · exact zero_le_one
  · exact pow_nonneg (div_nonneg ht (Nat.cast_nonneg _)) _

/-- `k! ≤ k^k` for all `k : ℕ`, giving `L_n(t) ≤ t^{J_n} / (J_n)!` for `t ≥ 0`. -/
lemma nat_factorial_le_pow_self (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hpow : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    exact Nat.mul_le_mul_left (k + 1) (ih.trans hpow)

theorem walkLn_le_pow_div_factorial (R n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    walkLn R n t ≤ t ^ walkJn R n / ((walkJn R n).factorial : ℝ) := by
  unfold walkLn
  split_ifs with h0
  · simp [h0]
  · rw [div_pow]
    have hfac_pos : (0 : ℝ) < ((walkJn R n).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hle : ((walkJn R n).factorial : ℝ) ≤ (walkJn R n : ℝ) ^ walkJn R n := by
      exact_mod_cast nat_factorial_le_pow_self (walkJn R n)
    exact div_le_div_of_nonneg_left (pow_nonneg ht _) hfac_pos hle

/-- AM–GM on the remaining `J_n` nonnegative gaps summing to at most `T`:
if `S` has cardinality `J_n`, `0 ≤ d p` for `p ∈ S`, and `∑ p ∈ S, d p ≤ T`, then
`∏ p ∈ S, d p ≤ L_n(T)`. -/
theorem prod_remaining_gaps_le_walkLn {ι : Type*} (R n : ℕ) {T : ℝ} (_hT : 0 ≤ T)
    (S : Finset ι) (hcard : S.card = walkJn R n) (d : ι → ℝ)
    (hd_nn : ∀ p ∈ S, 0 ≤ d p) (hd_sum : ∑ p ∈ S, d p ≤ T) :
    ∏ p ∈ S, d p ≤ walkLn R n T := by
  unfold walkLn
  split_ifs with h0
  · have hemp : S = ∅ := Finset.card_eq_zero.mp (hcard.trans h0)
    simp [hemp]
  · have hJ_pos : (0 : ℝ) < (walkJn R n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by rwa [hcard]
    -- Apply weighted AM-GM with equal weights `w_i = 1 / S.card`
    have hw_nn : ∀ p ∈ S, (0 : ℝ) ≤ (S.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hS_pos.le
    have hw_sum : ∑ _p ∈ S, (S.card : ℝ)⁻¹ = 1 := by
      simp [mul_inv_cancel₀ hS_pos.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted S (fun _ => (S.card : ℝ)⁻¹) d hw_nn hw_sum hd_nn
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun p hp => Real.rpow_nonneg (hd_nn p hp) _)
      hamgm (walkJn R n)
    have hLHS : (∏ p ∈ S, d p ^ (S.card : ℝ)⁻¹) ^ walkJn R n = ∏ p ∈ S, d p := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro p hp
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hd_nn p hp), hcard, inv_mul_cancel₀ hJ_pos.ne',
        Real.rpow_one]
    have hRHS : ∑ p ∈ S, (S.card : ℝ)⁻¹ * d p ≤ T / (walkJn R n : ℝ) := by
      rw [← Finset.mul_sum, hcard, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hd_sum hJ_pos.le
    rw [hLHS] at hpow
    exact hpow.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun p hp => mul_nonneg (hw_nn p hp) (hd_nn p hp))
      hRHS (walkJn R n))

/-! ### Part 3: Chronological stamp variation and Lemma `l:walkshape` -/

/-- Step 3 of Lemma `l:walkshape`: Along any monotone list of `q + 1` stamps `s : Fin (q + 1) → Fin m`,
if each shifted stamp `s' i` satisfies `|((s' i : ℕ) : ℝ) - (s i : ℕ)| ≤ 1` (at most a 1-bin shift),
then the normalized variation `∑_{i=0}^{q-1} |s'(i+1) - s'(i)| / m` is at most `1 + 2 q / m`. -/
theorem chronological_stamp_variation_le {m q : ℕ} (hm : 0 < m)
    (s s' : Fin (q + 1) → Fin m) (hs_mono : Monotone s)
    (hshift : ∀ i, |((s' i : ℕ) : ℝ) - (s i : ℕ)| ≤ 1) :
    (∑ i : Fin q, |((s' i.succ : ℕ) : ℝ) - (s' i.castSucc : ℕ)| / (m : ℝ)) ≤
      1 + 2 * (q : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have htri : ∀ i : Fin q,
      |((s' i.succ : ℕ) : ℝ) - (s' i.castSucc : ℕ)| ≤
        (((s i.succ : ℕ) : ℝ) - (s i.castSucc : ℕ)) + 2 := by
    intro i
    have hle : (s i.castSucc : ℕ) ≤ (s i.succ : ℕ) := hs_mono (Fin.castSucc_le_succ i)
    have h1 : ((s' i.succ : ℕ) : ℝ) - (s' i.castSucc : ℕ) =
        (((s' i.succ : ℕ) : ℝ) - (s i.succ : ℕ)) +
        (((s i.succ : ℕ) : ℝ) - (s i.castSucc : ℕ)) +
        (((s i.castSucc : ℕ) : ℝ) - (s' i.castSucc : ℕ)) := by ring
    rw [h1]
    have ha := abs_add_le
      ((((s' i.succ : ℕ) : ℝ) - (s i.succ : ℕ)) + (((s i.succ : ℕ) : ℝ) - (s i.castSucc : ℕ)))
      (((s i.castSucc : ℕ) : ℝ) - (s' i.castSucc : ℕ))
    have hb := abs_add_le (((s' i.succ : ℕ) : ℝ) - (s i.succ : ℕ))
      (((s i.succ : ℕ) : ℝ) - (s i.castSucc : ℕ))
    have hc : |((s i.succ : ℕ) : ℝ) - (s i.castSucc : ℕ)| =
        ((s i.succ : ℕ) : ℝ) - (s i.castSucc : ℕ) :=
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))
    have hd : |((s i.castSucc : ℕ) : ℝ) - (s' i.castSucc : ℕ)| ≤ 1 := by
      rw [abs_sub_comm]; exact hshift i.castSucc
    linarith [hshift i.succ]
  have htele : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
      ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hih := ih (fun i => f i.castSucc)
      have h1 : ∀ i : Fin k, f i.castSucc.succ - f i.castSucc.castSucc =
          f i.succ.castSucc - f i.castSucc.castSucc := fun i => rfl
      simp_rw [h1]
      rw [hih]
      have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
      have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
      rw [hlast, h0]
      ring
  have htele_s : ∑ i : Fin q, (((s i.succ : ℕ) : ℝ) - (s i.castSucc : ℕ)) =
      ((s (Fin.last q) : ℕ) : ℝ) - (s 0 : ℕ) :=
    htele q (fun i => ((s i : ℕ) : ℝ))
  calc ∑ i : Fin q, |((s' i.succ : ℕ) : ℝ) - (s' i.castSucc : ℕ)| / (m : ℝ)
      = (∑ i : Fin q, |((s' i.succ : ℕ) : ℝ) - (s' i.castSucc : ℕ)|) / (m : ℝ) := by
        rw [Finset.sum_div]
    _ ≤ (∑ i : Fin q, ((((s i.succ : ℕ) : ℝ) - (s i.castSucc : ℕ)) + 2)) / (m : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => htri i) hm_pos.le
    _ = (((s (Fin.last q) : ℕ) : ℝ) - (s 0 : ℕ) + 2 * (q : ℝ)) / (m : ℝ) := by
        rw [Finset.sum_add_distrib, htele_s]; simp; ring
    _ ≤ ((m : ℝ) + 2 * (q : ℝ)) / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ hm_pos.le
        have hlt : ((s (Fin.last q) : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (s (Fin.last q)).2
        have hnn : (0 : ℝ) ≤ (s 0 : ℕ) := Nat.cast_nonneg _
        linarith
    _ = 1 + 2 * (q : ℝ) / (m : ℝ) := by
        rw [add_div, div_self hm_pos.ne']

/-! ### Part 4: Kept-gap bound and Cauchy–Schwarz separation (Lemma `l:walkintegral`, `eq:wordbound`) -/

/-- Step 1 of Lemma `l:walkintegral`: Combining Lemma `l:lags` (`eq:lagcap`) in both copies on the
`min(R, n - 1)` shortest gaps `J` with `prod_remaining_gaps_le_walkLn` (AM–GM) on the remaining
`J_n` gaps yields
`∏_{p ∈ All} d_p ≤ L_n(T) * √(b(D) b̃(D)) * ∏_{e ∈ U ∪ Ũ} √(a_e ã_e)`. -/
theorem walkintegral_kept_gaps_bound {ι : Type*} [DecidableEq ι]
    (R n : ℕ) {M_cap T : ℝ} (hM : 1 ≤ M_cap) (hT : 0 ≤ T)
    (All J : Finset ι) (hJ_sub : J ⊆ All)
    (hcard_rem : (All \ J).card = walkJn R n)
    (d : ι → ℝ) (hd_nn : ∀ p ∈ All, 0 ≤ d p) (hd_le1 : ∀ p ∈ J, d p ≤ 1)
    (hd_sum : ∑ p ∈ All \ J, d p ≤ T)
    {b b_tilde A_prod At_prod : ℝ} (hb : 0 ≤ b) (hbt : 0 ≤ b_tilde)
    (hA : 0 ≤ A_prod) (_hAt : 0 ≤ At_prod)
    (hlags1 : ∏ p ∈ J, min 1 (M_cap * d p) ≤ b * A_prod)
    (hlags2 : ∏ p ∈ J, min 1 (M_cap * d p) ≤ b_tilde * At_prod) :
    ∏ p ∈ All, d p ≤
      walkLn R n T * Real.sqrt (b * b_tilde) * Real.sqrt (A_prod * At_prod) := by
  have hsplit : ∏ p ∈ All, d p = (∏ p ∈ J, d p) * ∏ p ∈ All \ J, d p := by
    rw [← Finset.prod_sdiff hJ_sub, mul_comm]
  have hrem : ∏ p ∈ All \ J, d p ≤ walkLn R n T :=
    prod_remaining_gaps_le_walkLn R n hT (All \ J) hcard_rem d
      (fun p hp => hd_nn p (Finset.sdiff_subset hp)) hd_sum
  have hJ_le_min : ∏ p ∈ J, d p ≤ ∏ p ∈ J, min 1 (M_cap * d p) := by
    have hprod_le : ∀ (s : Finset ι), (∀ p ∈ s, 0 ≤ d p) → (∀ p ∈ s, d p ≤ min 1 (M_cap * d p)) →
        ∏ p ∈ s, d p ≤ ∏ p ∈ s, min 1 (M_cap * d p) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
        intro hnn hle
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_nn : 0 ≤ d a := hnn a (Finset.mem_insert_self _ _)
        have ha_le : d a ≤ min 1 (M_cap * d a) := hle a (Finset.mem_insert_self _ _)
        have hs_nn : ∀ p ∈ s, 0 ≤ d p := fun p hp => hnn p (Finset.mem_insert_of_mem hp)
        have hs_le : ∀ p ∈ s, d p ≤ min 1 (M_cap * d p) := fun p hp => hle p (Finset.mem_insert_of_mem hp)
        exact mul_le_mul ha_le (ih hs_nn hs_le) (Finset.prod_nonneg hs_nn) (ha_nn.trans ha_le)
    exact hprod_le J (fun p hp => hd_nn p (hJ_sub hp)) fun p hp =>
      le_min (hd_le1 p hp) (by nlinarith [hd_nn p (hJ_sub hp)])
  have hJ_gm : ∏ p ∈ J, min 1 (M_cap * d p) ≤
      Real.sqrt (b * b_tilde) * Real.sqrt (A_prod * At_prod) := by
    have hnn : 0 ≤ ∏ p ∈ J, min 1 (M_cap * d p) :=
      Finset.prod_nonneg fun p hp => le_min zero_le_one (mul_nonneg (by linarith) (hd_nn p (hJ_sub hp)))
    have hsq : (∏ p ∈ J, min 1 (M_cap * d p)) ^ 2 ≤ (b * b_tilde) * (A_prod * At_prod) := by
      have hmul := mul_le_mul hlags1 hlags2 hnn (mul_nonneg hb hA)
      nlinarith [sq (∏ p ∈ J, min 1 (M_cap * d p))]
    rw [← Real.sqrt_mul (mul_nonneg hb hbt), ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  rw [hsplit]
  have hJ_nn : 0 ≤ ∏ p ∈ J, d p := Finset.prod_nonneg fun p hp => hd_nn p (hJ_sub hp)
  have hrem_nn : 0 ≤ ∏ p ∈ All \ J, d p :=
    Finset.prod_nonneg fun p hp => hd_nn p (Finset.sdiff_subset hp)
  have h1 := mul_le_mul (hJ_le_min.trans hJ_gm) hrem hrem_nn
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  linarith [show Real.sqrt (b * b_tilde) * Real.sqrt (A_prod * At_prod) * walkLn R n T =
    walkLn R n T * Real.sqrt (b * b_tilde) * Real.sqrt (A_prod * At_prod) by ring]

/-- Step 2 of Lemma `l:walkintegral`: Cauchy–Schwarz across the two copies over a finite set of
realized stamp lists `L`:
`∑ l ∈ L, √(f l * f̃ l) ≤ √((∑ l ∈ L, f l) * (∑ l ∈ L, f̃ l))`. -/
theorem sum_sqrt_mul_le_sqrt_mul_sum {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i) :
    ∑ i ∈ S, Real.sqrt (f i * g i) ≤ Real.sqrt ((∑ i ∈ S, f i) * (∑ i ∈ S, g i)) := by
  have hsum_nn : 0 ≤ ∑ i ∈ S, Real.sqrt (f i * g i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hsum_nn]
  apply Real.sqrt_le_sqrt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (f i)) (fun i => Real.sqrt (g i))
  have h1 : ∑ i ∈ S, Real.sqrt (f i) * Real.sqrt (g i) = ∑ i ∈ S, Real.sqrt (f i * g i) :=
    Finset.sum_congr rfl fun i hi => (Real.sqrt_mul (hf i hi) (g i)).symm
  have h2 : ∑ i ∈ S, Real.sqrt (f i) ^ 2 = ∑ i ∈ S, f i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi)
  have h3 : ∑ i ∈ S, Real.sqrt (g i) ^ 2 = ∑ i ∈ S, g i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hg i hi)
  rwa [h1, h2, h3] at hcs

end Section3
end CoulombR3
