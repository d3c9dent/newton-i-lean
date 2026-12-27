import Mathlib
import CoulombR3.Section1.Defs
import CoulombR3.Section1.Calculus
import CoulombR3.Section1.Virial

/-!
# Section 1.1: Occupation Times for a Finite Group (Proposition 1.1)

Formalization of Proposition 1.1 (`p:occupation`) of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*:

- `proposition_1_1`: General occupation-time covering bound on compact intervals `|J| ≤ 1` with
  `Q ≥ a N^{-1/3}` and `p ≥ a / (N Q²)`.
- `proposition_1_1_unperturbed`: The `L₀ = G = 0` case on arbitrary compact intervals `J` and
  arbitrary `Q > 0`, with `p ≥ a / (N Q²)`.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-! ### Helper 1: Splitting rule (Step 1) -/

/-- Step 1 splitting rule: if `Fin k` is partitioned into two nonempty subsets `S₁, S₂` that remain
separated by strictly more than `p` on `S.J`, and every interacting cross pair has integrated
inverse-square force at most `M_cross * Q`, then any covering bound for smaller groups with
external-force budget `M + k * M_cross` transfers to `S`. -/
private lemma splitting_rule {k : ℕ} (S : GroupSystem k) {p Q M M_cross : ℝ}
    (hQ : 0 < Q) (hM_cross : 0 ≤ M_cross)
    (hB : ∀ i, ∫ t in S.t₀..S.t₁, ‖S.B i t‖ ≤ M * Q)
    {S₁ S₂ : Finset (Fin k)} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hdisj : Disjoint S₁ S₂) (huniv : S₁ ∪ S₂ = Finset.univ)
    (hsep : ∀ i ∈ S₁, ∀ j ∈ S₂, ∀ t ∈ S.J, p < ‖S.x i t - S.x j t‖)
    (hcross : ∀ i ∈ S₁, ∀ j ∈ S₂, S.sim i j →
      S.N⁻¹ * ∫ t in S.t₀..S.t₁, (S.r i j t ^ 2)⁻¹ ≤ M_cross * Q)
    {C : ℕ}
    (hIH : ∀ (m : ℕ), m < k → ∀ (S' : GroupSystem m),
      S'.t₀ = S.t₀ → S'.t₁ = S.t₁ → S'.N = S.N → S'.L₀ = S.L₀ →
      (∀ i, ∃ i₀ : Fin k, ∀ t ∈ S'.J, S'.g i t = S.g i₀ t) →
      (∀ i, ∫ t in S'.t₀..S'.t₁, ‖S'.B i t‖ ≤ (M + (k : ℝ) * M_cross) * Q) →
      ∀ i j : Fin m, i ≠ j → CoveredByIntervals (S'.visitSet p Q i j) C (p / Q)) :
    ∀ i j : Fin k, i ≠ j → CoveredByIntervals (S.visitSet p Q i j) C (p / Q) := by
  have hside : ∀ (A B : Finset (Fin k)),
      A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = Finset.univ →
      (∀ i ∈ A, ∀ j ∈ B, S.sim i j →
        S.N⁻¹ * ∫ t in S.t₀..S.t₁, (S.r i j t ^ 2)⁻¹ ≤ M_cross * Q) →
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → CoveredByIntervals (S.visitSet p Q i j) C (p / Q) := by
    intro A B _ hBne hAB_disj hAB_univ hAB_cross i hi j hj hij
    have hA_lt : A.card < k := by
      have hcard : A.card + B.card = k := by
        rw [← Finset.card_union_of_disjoint hAB_disj, hAB_univ, Finset.card_univ, Fintype.card_fin]
      have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
      omega
    let eEquiv : Fin A.card ≃ {x // x ∈ A} := A.equivFin.symm
    let e : Fin A.card → Fin k := fun r => (eEquiv r).1
    have he_inj : Function.Injective e := Subtype.val_injective.comp eEquiv.injective
    have himg : Finset.univ.image e = A := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, e]
      constructor
      · rintro ⟨r, rfl⟩; exact (eEquiv r).2
      · intro hx; exact ⟨eEquiv.symm ⟨x, hx⟩, by simp⟩
    let S' := S.subSystem e he_inj
    have hB' : ∀ r : Fin A.card, ∫ t in S'.t₀..S'.t₁, ‖S'.B r t‖ ≤ (M + (k : ℝ) * M_cross) * Q := by
      intro r
      let out : Finset (Fin k) := (S.partners (e r)).filter (fun l => l ∉ Finset.univ.image e)
      have hout_sub : ∀ l ∈ out, l ∈ B ∧ S.sim (e r) l := by
        intro l hl
        simp only [out, Finset.mem_filter, S.mem_partners, himg] at hl
        have hl_univ : l ∈ A ∪ B := hAB_univ.symm ▸ Finset.mem_univ l
        rcases Finset.mem_union.mp hl_univ with hA | hB'
        · exact absurd hA hl.2
        · exact ⟨hB', hl.1⟩
      have hnorm_le : ∀ t ∈ S.J,
          ‖S'.B r t‖ ≤ ‖S.B (e r) t‖ + S.N⁻¹ * ∑ l ∈ out, (S.r (e r) l t ^ 2)⁻¹ := by
        intro t _
        change ‖S.B (e r) t + S.N⁻¹ • ∑ l ∈ out, coulombK (S.x (e r) t - S.x l t)‖ ≤ _
        calc ‖S.B (e r) t + S.N⁻¹ • ∑ l ∈ out, coulombK (S.x (e r) t - S.x l t)‖
            ≤ ‖S.B (e r) t‖ + ‖S.N⁻¹ • ∑ l ∈ out, coulombK (S.x (e r) t - S.x l t)‖ :=
              norm_add_le _ _
          _ = ‖S.B (e r) t‖ + S.N⁻¹ * ‖∑ l ∈ out, coulombK (S.x (e r) t - S.x l t)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr S.hN)]
          _ ≤ ‖S.B (e r) t‖ + S.N⁻¹ * ∑ l ∈ out, ‖coulombK (S.x (e r) t - S.x l t)‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (norm_sum_le out (fun l => coulombK (S.x (e r) t - S.x l t)))
                (inv_nonneg.mpr S.hN.le))
          _ = ‖S.B (e r) t‖ + S.N⁻¹ * ∑ l ∈ out, (S.r (e r) l t ^ 2)⁻¹ := by
              congr 2; exact Finset.sum_congr rfl fun l _ => norm_coulombK _
      have hint_l : ∀ l ∈ out, IntervalIntegrable (fun t => (S.r (e r) l t ^ 2)⁻¹) volume S.t₀ S.t₁ := by
        intro l hl
        have hsim := (hout_sub l hl).2
        refine ContinuousOn.intervalIntegrable_of_Icc S.ht ?_
        have hsub : ContinuousOn (fun t => S.x (e r) t - S.x l t) S.J :=
          (S.hx_cont (e r)).sub (S.hx_cont l)
        exact (hsub.norm.pow 2).inv₀ fun t ht =>
          pow_ne_zero 2 (ne_of_gt (S.hsep (e r) l hsim.1 hsim.2 t ht))
      have hint_sum : IntervalIntegrable
          (fun t => ∑ l ∈ out, (S.r (e r) l t ^ 2)⁻¹) volume S.t₀ S.t₁ :=
        intervalIntegrable_finset_sum_real out hint_l
      have hint_rhs : IntervalIntegrable
          (fun t => ‖S.B (e r) t‖ + S.N⁻¹ * ∑ l ∈ out, (S.r (e r) l t ^ 2)⁻¹) volume S.t₀ S.t₁ :=
        (S.hB_int (e r)).norm.add (hint_sum.const_mul S.N⁻¹)
      have hle := intervalIntegral.integral_mono_on S.ht (S'.hB_int r).norm hint_rhs hnorm_le
      rw [intervalIntegral.integral_add (S.hB_int (e r)).norm (hint_sum.const_mul S.N⁻¹),
        intervalIntegral.integral_const_mul] at hle
      have hsum_int : ∫ t in S.t₀..S.t₁, (∑ l ∈ out, (S.r (e r) l t ^ 2)⁻¹) =
          ∑ l ∈ out, ∫ t in S.t₀..S.t₁, (S.r (e r) l t ^ 2)⁻¹ :=
        integral_finset_sum_real out hint_l
      rw [hsum_int, Finset.mul_sum] at hle
      have hcross_sum : ∑ l ∈ out, S.N⁻¹ * ∫ t in S.t₀..S.t₁, (S.r (e r) l t ^ 2)⁻¹ ≤
          (out.card : ℝ) * (M_cross * Q) := by
        calc ∑ l ∈ out, S.N⁻¹ * ∫ t in S.t₀..S.t₁, (S.r (e r) l t ^ 2)⁻¹
            ≤ ∑ _l ∈ out, M_cross * Q := by
              refine Finset.sum_le_sum fun l hl => ?_
              exact hAB_cross (e r) (eEquiv r).2 l (hout_sub l hl).1 (hout_sub l hl).2
          _ = (out.card : ℝ) * (M_cross * Q) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hout_card : (out.card : ℝ) ≤ (k : ℝ) := by
        have : out.card ≤ k := by
          have := Finset.card_le_univ out
          simpa [Fintype.card_fin] using this
        exact_mod_cast this
      have h1 := hB (e r)
      have hMQ_nn : 0 ≤ M_cross * Q := mul_nonneg hM_cross hQ.le
      change ∫ t in S.t₀..S.t₁, ‖S'.B r t‖ ≤ (M + (k : ℝ) * M_cross) * Q
      nlinarith
    let i' : Fin A.card := eEquiv.symm ⟨i, hi⟩
    let j' : Fin A.card := eEquiv.symm ⟨j, hj⟩
    have hij' : i' ≠ j' := fun h => hij (by
      have := congrArg e h
      simpa [i', j', e] using this)
    have hcov := hIH A.card hA_lt S' rfl rfl rfl rfl (fun r => ⟨e r, fun _ _ => rfl⟩) hB' i' j' hij'
    have hvisit_eq : S.visitSet p Q i j = S'.visitSet p Q i' j' := by
      ext t
      have hei : e i' = i := by simp [i', e]
      have hej : e j' = j := by simp [j', e]
      simp only [GroupSystem.visitSet, GroupSystem.J, GroupSystem.sim, S', GroupSystem.subSystem,
        hei, hej, ne_eq, hij, hij', not_false_eq_true, and_true]
    rw [hvisit_eq]
    exact hcov
  intro i j hij
  have hi_mem : i ∈ S₁ ∪ S₂ := huniv.symm ▸ Finset.mem_univ i
  have hj_mem : j ∈ S₁ ∪ S₂ := huniv.symm ▸ Finset.mem_univ j
  rcases Finset.mem_union.mp hi_mem with hi1 | hi2 <;>
  rcases Finset.mem_union.mp hj_mem with hj1 | hj2
  · exact hside S₁ S₂ hS₁ hS₂ hdisj huniv hcross i hi1 j hj1 hij
  · have hempty : S.visitSet p Q i j = ∅ := by
      ext t; simp only [GroupSystem.visitSet, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro ht hle _
      linarith [hsep i hi1 j hj2 t ht]
    rw [hempty]
    exact (CoveredByIntervals.empty (p / Q)).mono_card (Nat.zero_le C)
  · have hempty : S.visitSet p Q i j = ∅ := by
      ext t; simp only [GroupSystem.visitSet, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro ht hle _
      have hgt := hsep j hj1 i hi2 t ht
      rw [norm_sub_rev] at hgt
      linarith
    rw [hempty]
    exact (CoveredByIntervals.empty (p / Q)).mono_card (Nat.zero_le C)
  · refine hside S₂ S₁ hS₂ hS₁ hdisj.symm (by rw [Finset.union_comm]; exact huniv) ?_ i hi2 j hj2 hij
    intro a ha b hb hsim
    have h := hcross b hb a ha (S.sim_symm hsim)
    simpa [GroupSystem.r, norm_sub_rev] using h

/-! ### Helper 2: Maximum of `‖u_i - u_j‖` on `J` -/

private lemma exists_max_uDiff {k : ℕ} (hk : 1 ≤ k) (S : GroupSystem k) :
    ∃ (Y : ℝ), 0 ≤ Y ∧
      (∀ i j : Fin k, ∀ t ∈ S.J, ‖S.u i t - S.u j t‖ ≤ Y) ∧
      ∃ (i₀ j₀ : Fin k) (t₀ : ℝ), t₀ ∈ S.J ∧ ‖S.u i₀ t₀ - S.u j₀ t₀‖ = Y := by
  have hne_J : S.J.Nonempty := ⟨S.t₀, ⟨le_rfl, S.ht⟩⟩
  have hmax_pair : ∀ p : Fin k × Fin k,
      ∃ t ∈ S.J, ∀ s ∈ S.J, ‖S.u p.1 s - S.u p.2 s‖ ≤ ‖S.u p.1 t - S.u p.2 t‖ := by
    intro p
    have hcont : ContinuousOn (fun t => ‖S.u p.1 t - S.u p.2 t‖) S.J :=
      ((S.hu_cont p.1).sub (S.hu_cont p.2)).norm
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hne_J hcont
    exact ⟨t, ht, fun s hs => hmax hs⟩
  choose tmax htmax_mem htmax_ge using hmax_pair
  have hne_pairs : (Finset.univ : Finset (Fin k × Fin k)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨p₀, _, hp₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin k × Fin k => ‖S.u p.1 (tmax p) - S.u p.2 (tmax p)‖) hne_pairs
  refine ⟨‖S.u p₀.1 (tmax p₀) - S.u p₀.2 (tmax p₀)‖, norm_nonneg _, ?_,
    p₀.1, p₀.2, tmax p₀, htmax_mem p₀, rfl⟩
  intro i j t ht
  exact (htmax_ge (i, j) t ht).trans (hp₀_max (i, j) (Finset.mem_univ _))

/-! ### Helper 3: Endpoint-sorting complement partition for Step 5 Case 2 -/

private lemma interval_complement_partition {a b : ℝ} (hab : a ≤ b) {m : ℕ}
    (α β : Fin m → ℝ) (hα : ∀ r, a ≤ α r) (hαβ : ∀ r, α r ≤ β r) (hβ : ∀ r, β r ≤ b) :
    ∃ (L : ℕ) (s : Fin (L + 1) → ℝ),
      1 ≤ L ∧ L ≤ 2 * m + 1 ∧
      s 0 = a ∧ s (Fin.last L) = b ∧
      (∀ q : Fin L, s q.castSucc ≤ s q.succ) ∧
      (∀ q : Fin L, s q.castSucc < s q.succ →
        (∃ r : Fin m, Icc (s q.castSucc) (s q.succ) ⊆ Icc (α r) (β r)) ∨
        (∀ r : Fin m, Disjoint (Ioo (s q.castSucc) (s q.succ)) (Ioo (α r) (β r)))) := by
  let pts : List ℝ := ([a, b] ++ (List.finRange m).map α ++ (List.finRange m).map β).mergeSort (· ≤ ·)
  have hpts_len : pts.length = 2 + 2 * m := by
    simp [pts]
    omega
  have hpts_sorted : pts.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
  have hpts_mem : ∀ x, x ∈ pts ↔ x = a ∨ x = b ∨ (∃ r : Fin m, α r = x) ∨ (∃ r : Fin m, β r = x) := by
    intro x
    simp [pts, List.mem_mergeSort, or_assoc]
  have hpts_bounds : ∀ x ∈ pts, a ≤ x ∧ x ≤ b := by
    intro x hx
    rw [hpts_mem] at hx
    rcases hx with rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · exact ⟨hα r, (hαβ r).trans (hβ r)⟩
    · exact ⟨(hα r).trans (hαβ r), hβ r⟩
  let L : ℕ := 2 * m + 1
  let s : Fin (L + 1) → ℝ := fun q => pts.get ⟨q.1, by omega⟩
  have hs_mono : ∀ i j : Fin (L + 1), i ≤ j → s i ≤ s j := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.mp hpts_sorted ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hlt
  have hs0 : s 0 = a := by
    have hge : a ≤ s 0 := (hpts_bounds _ (List.get_mem _ _)).1
    have ha_mem : a ∈ pts := (hpts_mem a).mpr (Or.inl rfl)
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ha_mem
    have hle : s 0 ≤ a := by
      rw [← hidx]
      exact hs_mono 0 ⟨idx.1, by omega⟩ (Nat.zero_le _)
    exact le_antisymm hle hge
  have hslast : s (Fin.last L) = b := by
    have hle : s (Fin.last L) ≤ b := (hpts_bounds _ (List.get_mem _ _)).2
    have hb_mem : b ∈ pts := (hpts_mem b).mpr (Or.inr (Or.inl rfl))
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hb_mem
    have hge : b ≤ s (Fin.last L) := by
      rw [← hidx]
      exact hs_mono ⟨idx.1, by omega⟩ (Fin.last L) (by change idx.1 ≤ L; omega)
    exact le_antisymm hle hge
  have hno_between : ∀ (q : Fin L) (x : ℝ), x ∈ pts → ¬ (s q.castSucc < x ∧ x < s q.succ) := by
    intro q x hx ⟨h1, h2⟩
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hx
    have hle_or_ge : idx.1 ≤ q.1 ∨ q.1 + 1 ≤ idx.1 := by omega
    rcases hle_or_ge with hle | hge
    · have : x ≤ s q.castSucc := by
        rw [← hidx]
        exact hs_mono ⟨idx.1, by omega⟩ q.castSucc hle
      linarith
    · have : s q.succ ≤ x := by
        rw [← hidx]
        exact hs_mono q.succ ⟨idx.1, by omega⟩ hge
      linarith
  refine ⟨L, s, by omega, le_rfl, hs0, hslast, fun q => hs_mono q.castSucc q.succ (Nat.le_succ _), ?_⟩
  intro q hlt
  by_cases hall : ∀ r : Fin m, Disjoint (Ioo (s q.castSucc) (s q.succ)) (Ioo (α r) (β r))
  · exact Or.inr hall
  · left
    push Not at hall
    rcases hall with ⟨r, hnot⟩
    rw [Set.not_disjoint_iff] at hnot
    rcases hnot with ⟨x, ⟨hx1, hx2⟩, ⟨hαx, hxβ⟩⟩
    have hα_le : α r ≤ s q.castSucc := by
      by_contra hgt
      push Not at hgt
      exact hno_between q (α r) ((hpts_mem _).mpr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))))
        ⟨hgt, hαx.trans hx2⟩
    have hβ_ge : s q.succ ≤ β r := by
      by_contra hlt'
      push Not at hlt'
      exact hno_between q (β r) ((hpts_mem _).mpr (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))))
        ⟨hx1.trans hxβ, hlt'⟩
    exact ⟨r, fun t ht => ⟨hα_le.trans ht.1, ht.2.trans hβ_ge⟩⟩

/-! ### Helper 4: Covering a subinterval via consecutive partition points -/

private lemma covered_of_partition {a b len : ℝ} {n : ℕ} (hn : 1 ≤ n) {s : Fin (n + 1) → ℝ}
    (hs0 : s 0 = a) (hsn : s (Fin.last n) = b)
    (hmono : ∀ r : Fin n, s r.castSucc ≤ s r.succ)
    {E : Set ℝ} (hE : E ⊆ Icc a b) {C : ℕ}
    (hpiece : ∀ r : Fin n, CoveredByIntervals (E ∩ Icc (s r.castSucc) (s r.succ)) C len) :
    CoveredByIntervals E (n * C) len := by
  have hunion : E ⊆ ⋃ r : Fin n, (E ∩ Icc (s r.castSucc) (s r.succ)) := by
    intro x hx
    have hxab := hE hx
    have hreach : ∀ m : ℕ, (hm : m ≤ n) → a ≤ x → x ≤ s ⟨m, by omega⟩ →
        ∃ r : Fin n, x ∈ Icc (s r.castSucc) (s r.succ) := by
      intro m
      induction m with
      | zero =>
        intro _ hax hxs0
        have hs0' : s ⟨0, by omega⟩ = a := hs0
        rw [hs0'] at hxs0
        have hx_eq : x = a := le_antisymm hxs0 hax
        rw [hx_eq]
        refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · change s 0 ≤ a; rw [hs0]
        · change a ≤ s (Fin.succ ⟨0, by omega⟩)
          have := hmono ⟨0, by omega⟩
          simpa [hs0] using this
      | succ m ih =>
        intro hm hax hxsm
        by_cases hle : x ≤ s ⟨m, by omega⟩
        · exact ih (Nat.le_of_succ_le hm) hax hle
        · push Not at hle
          exact ⟨⟨m, by omega⟩, ⟨hle.le, hxsm⟩⟩
    exact mem_iUnion.mpr (let ⟨r, hr⟩ := hreach n le_rfl hxab.1 (hsn.symm ▸ hxab.2); ⟨r, hx, hr⟩)
  exact (CoveredByIntervals.biUnion_fin_const hpiece).mono_set hunion

/-! ### Helper 5: Restricting `B` integral and `g` bound to a subinterval -/

private lemma restrict_B_le {k : ℕ} (S : GroupSystem k) {a b M Q : ℝ}
    (hab : a ≤ b) (ha : a ∈ S.J) (hb : b ∈ S.J)
    (hB : ∀ i, ∫ t in S.t₀..S.t₁, ‖S.B i t‖ ≤ M * Q) (i : Fin k) :
    ∫ t in a..b, ‖(S.restrict a b hab ha hb).B i t‖ ≤ M * Q := by
  have h1 : ∫ t in a..b, ‖S.B i t‖ ≤ ∫ t in S.t₀..S.t₁, ‖S.B i t‖ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le S.ht]
    exact setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le S.ht).mp (S.hB_int i).norm)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => norm_nonneg _)
      (Filter.Eventually.of_forall (Ioc_subset_Ioc ha.1 hb.2))
  exact h1.trans (hB i)

/-! ### Helper 6: `rpow` cube identity for `N^{-1/3}` -/

private lemma rpow_neg_one_third_cube {N : ℝ} (hN : 0 < N) :
    (N ^ (-(1 / 3 : ℝ))) ^ 3 = N⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  norm_num [Real.rpow_neg_one]

private lemma g_bound_of_NQ3 {G N Q η : ℝ} (hG : 0 ≤ G) (hN : 0 < N) (hQ : 0 < Q) (hη : 0 < η)
    (hNQ3 : (G / η) ^ 3 ≤ N * Q ^ 3) :
    G * N ^ (-(1 / 3 : ℝ)) ≤ η * Q := by
  have hnn1 : 0 ≤ G * N ^ (-(1 / 3 : ℝ)) := mul_nonneg hG (Real.rpow_nonneg hN.le _)
  have hnn2 : 0 ≤ η * Q := mul_nonneg hη.le hQ.le
  have hcube : (G * N ^ (-(1 / 3 : ℝ))) ^ 3 ≤ (η * Q) ^ 3 := by
    rw [mul_pow, mul_pow, rpow_neg_one_third_cube hN]
    have h1 : G ^ 3 / η ^ 3 ≤ N * Q ^ 3 := by rwa [div_pow] at hNQ3
    have h2 : G ^ 3 ≤ N * (η ^ 3 * Q ^ 3) := by
      have := (div_le_iff₀ (pow_pos hη 3)).mp h1
      linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hN]
    linarith
  by_contra hlt
  push Not at hlt
  have : (η * Q) ^ 3 < (G * N ^ (-(1 / 3 : ℝ))) ^ 3 :=
    pow_lt_pow_left₀ hlt hnn2 (by norm_num)
  linarith

private lemma Ng4_bound_of_NQ3 {G N Q len : ℝ} (hG : 0 ≤ G) (hN : 0 < N) (hQ : 0 < Q)
    (hlen_nn : 0 ≤ len) (hlen_le : len ≤ 1)
    (hNQ3 : G ^ 12 ≤ N * Q ^ 3) :
    N * (G * N ^ (-(1 / 3 : ℝ))) ^ 4 * len ≤ Q := by
  have h1 : N * (G * N ^ (-(1 / 3 : ℝ))) ^ 4 = G ^ 4 * N ^ (-(1 / 3 : ℝ)) := by
    have hpow : (G * N ^ (-(1 / 3 : ℝ))) ^ 4 = G ^ 4 * (N ^ (-(1 / 3 : ℝ))) ^ 4 := mul_pow _ _ 4
    have h4 : (N ^ (-(1 / 3 : ℝ))) ^ 4 = N⁻¹ * N ^ (-(1 / 3 : ℝ)) := by
      rw [pow_succ, rpow_neg_one_third_cube hN]
    rw [hpow, h4]
    have hNne : N ≠ 0 := ne_of_gt hN
    field_simp [hNne]
  have h2 : G ^ 4 * N ^ (-(1 / 3 : ℝ)) ≤ Q := by
    have hG4 : 0 ≤ G ^ 4 := by positivity
    have h3 := g_bound_of_NQ3 hG4 hN hQ one_pos (by
      rw [div_one, ← pow_mul]
      exact hNQ3)
    simpa using h3
  have hnn : 0 ≤ G ^ 4 * N ^ (-(1 / 3 : ℝ)) := mul_nonneg (by positivity) (Real.rpow_nonneg hN.le _)
  rw [h1]
  nlinarith

/-! ### Main induction (Steps 1–5 combined) -/

private lemma single_le_sum_univ {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (a : α) : f a ≤ ∑ x : α, f x :=
  Finset.single_le_sum (fun x _ => hf x) (Finset.mem_univ a)

set_option maxHeartbeats 800000 in
/-- Unified strong induction on `k` covering both the general case (`|J| ≤ 1`, `Q ≥ a N^{-1/3}`)
and the unperturbed case (`L₀ = G = 0`, arbitrary compact `J` and `Q > 0`). -/
theorem occupation_ind (k : ℕ) :
    ∀ (L₀ G a : ℝ), 0 ≤ L₀ → 0 ≤ G → 0 < a →
    ∀ (M : ℝ), 0 ≤ M →
    ∃ C : ℕ, ∀ (S : GroupSystem k) (p Q : ℝ),
      S.L₀ = L₀ →
      0 < Q →
      a / (S.N * Q ^ 2) ≤ p →
      (∀ i, ∀ t ∈ S.J, ‖S.g i t‖ ≤ G * S.N ^ (-(1 / 3 : ℝ))) →
      (∀ i, ∫ t in S.t₀..S.t₁, ‖S.B i t‖ ≤ M * Q) →
      ((L₀ = 0 ∧ G = 0) ∨ (S.t₁ - S.t₀ ≤ 1 ∧ a * S.N ^ (-(1 / 3 : ℝ)) ≤ Q)) →
      ∀ i j : Fin k, i ≠ j → CoveredByIntervals (S.visitSet p Q i j) C (p / Q) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro L₀ G a hL₀ hG ha M hM
    -- Base cases `k = 0` and `k = 1`: vacuously no distinct pair `i ≠ j`.
    by_cases hk2 : k < 2
    · refine ⟨0, fun S p Q _ _ _ _ _ _ i j hij => ?_⟩
      omega
    push Not at hk2
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    -- Extract the IH covering function `C_ih (m < k) (M' ≥ 0)`.
    have hIH_fun : ∀ (m : ℕ), m < k → ∀ (M' : ℝ), 0 ≤ M' →
        ∃ C : ℕ, ∀ (S' : GroupSystem m) (p Q : ℝ),
          S'.L₀ = L₀ → 0 < Q → a / (S'.N * Q ^ 2) ≤ p →
          (∀ i, ∀ t ∈ S'.J, ‖S'.g i t‖ ≤ G * S'.N ^ (-(1 / 3 : ℝ))) →
          (∀ i, ∫ t in S'.t₀..S'.t₁, ‖S'.B i t‖ ≤ M' * Q) →
          ((L₀ = 0 ∧ G = 0) ∨ (S'.t₁ - S'.t₀ ≤ 1 ∧ a * S'.N ^ (-(1 / 3 : ℝ)) ≤ Q)) →
          ∀ i j : Fin m, i ≠ j → CoveredByIntervals (S'.visitSet p Q i j) C (p / Q) :=
      fun m hm M' hM' => ih m hm L₀ G a hL₀ hG ha M' hM'
    let C_ih (m : ℕ) (M' : ℝ) : ℕ :=
      if h : m < k ∧ 0 ≤ M' then Classical.choose (hIH_fun m h.1 M' h.2) else 0
    let C_sub (M' : ℝ) : ℕ := ∑ m : Fin k, C_ih m.1 M'
    have hC_sub_works : ∀ (M' : ℝ), 0 ≤ M' →
        ∀ (m : ℕ), m < k → ∀ (S' : GroupSystem m) (p Q : ℝ),
          S'.L₀ = L₀ → 0 < Q → a / (S'.N * Q ^ 2) ≤ p →
          (∀ i, ∀ t ∈ S'.J, ‖S'.g i t‖ ≤ G * S'.N ^ (-(1 / 3 : ℝ))) →
          (∀ i, ∫ t in S'.t₀..S'.t₁, ‖S'.B i t‖ ≤ M' * Q) →
          ((L₀ = 0 ∧ G = 0) ∨ (S'.t₁ - S'.t₀ ≤ 1 ∧ a * S'.N ^ (-(1 / 3 : ℝ)) ≤ Q)) →
          ∀ i j : Fin m, i ≠ j → CoveredByIntervals (S'.visitSet p Q i j) (C_sub M') (p / Q) := by
      intro M' hM' m hm S' p Q hSL₀ hQ hp hg hB hreg i j hij
      have hspec := Classical.choose_spec (hIH_fun m hm M' hM') S' p Q hSL₀ hQ hp hg hB hreg i j hij
      have hle : C_ih m M' ≤ C_sub M' := by
        have h1 : C_ih m M' ≤ ∑ r : Fin k, C_ih r.1 M' :=
          Finset.single_le_sum (f := fun r : Fin k => C_ih r.1 M') (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ ⟨m, hm⟩)
        exact h1
      have heq : C_ih m M' = Classical.choose (hIH_fun m hm M' hM') :=
        dif_pos ⟨hm, hM'⟩
      exact hspec.mono_card (heq ▸ hle)
    -- Step 2–5 fixed constants depending ONLY on `(k, L₀, G, a, M)`.
    let T₀ : ℝ := (1 + 160 * (k : ℝ) ^ 2 * L₀)⁻¹
    have hT₀_pos : 0 < T₀ := by
      have : 0 < 1 + 160 * (k : ℝ) ^ 2 * L₀ := by positivity
      exact inv_pos.mpr this
    have hT₀_le1 : T₀ ≤ 1 := by
      have : 1 ≤ 1 + 160 * (k : ℝ) ^ 2 * L₀ := by nlinarith [sq_nonneg (k : ℝ)]
      exact inv_le_one_of_one_le₀ this
    have hL₀T₀ : 10 * (k : ℝ) ^ 2 * L₀ * T₀ ^ 2 ≤ 1 / 16 := by
      have hden : 0 < 1 + 160 * (k : ℝ) ^ 2 * L₀ := by positivity
      have h1 : 10 * (k : ℝ) ^ 2 * L₀ * T₀ ≤ 1 / 16 := by
        unfold T₀
        rw [← div_eq_mul_inv, div_le_iff₀ hden]
        linarith
      have h2 : T₀ ^ 2 ≤ T₀ := by nlinarith
      have hnn : 0 ≤ 10 * (k : ℝ) ^ 2 * L₀ := by positivity
      nlinarith
    -- Constants for Step 3 & Step 4:
    let K_A : ℝ := (k : ℝ) ^ 2 * (3 + (k : ℝ) * M)
    have hK_A_pos : 0 < K_A := by positivity
    let K_H : ℝ := (k : ℝ) ^ 2 * M + K_A
    have hK_H_pos : 0 < K_H := by positivity
    let H₀ : ℝ := max 1 (16 * K_H + 1)
    have hH₀_ge1 : 1 ≤ H₀ := le_max_left _ _
    have hH₀_pos : 0 < H₀ := lt_of_lt_of_le one_pos hH₀_ge1
    let c_E : ℝ := (16 * H₀ ^ 2)⁻¹
    have hc_E_pos : 0 < c_E := by positivity
    have hc_E_le : c_E ≤ 1 / 8 := by
      have : 8 ≤ 16 * H₀ ^ 2 := by nlinarith
      calc c_E = (16 * H₀ ^ 2)⁻¹ := rfl
        _ ≤ 8⁻¹ := inv_anti₀ (by norm_num) this
        _ = 1 / 8 := by norm_num
    let lam : ℝ := min (c_E / 2) (1 / (2 * (k : ℝ)))
    have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
    have hlam_sum : lam + (k : ℝ) * lam ^ 2 / 2 < c_E := by
      have h1 : lam ≤ c_E / 2 := min_le_left _ _
      have h2 : lam ≤ 1 / (2 * (k : ℝ)) := min_le_right _ _
      have h3 : (k : ℝ) * lam ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left h2 hk_pos.le
        have hcalc : (k : ℝ) * (1 / (2 * (k : ℝ))) = 1 / 2 := by field_simp [ne_of_gt hk_pos]
        linarith
      nlinarith
    -- Threshold `N₀` for `N Q³` (used in the general case).
    let N₀ : ℝ := max 1 (max (G ^ 12) (max ((4 * G) ^ 3) ((8 * (k : ℝ) * G / lam) ^ 3)))
    have hN₀_ge1 : 1 ≤ N₀ := le_max_left _ _
    -- Budget constants for the two induction calls and the variation partition.
    let M_diam : ℝ := M + (k : ℝ) * (1 / T₀)
    have hM_diam_nn : 0 ≤ M_diam := by positivity
    let M_case2 : ℝ := M + (k : ℝ) * ((k : ℝ) / (lam * a))
    have hM_case2_nn : 0 ≤ M_case2 := by positivity
    -- Variation bound `M_var` for the Step 5 oscillation partition.
    let M_var : ℝ :=
      (k : ℝ) ^ 2 * (4 * (k : ℝ) / lam) * (2 * K_A + (1 + (k : ℝ) * M)) +
      (2 / lam) * (2 * K_A)
    have hM_var_nn : 0 ≤ M_var := by positivity
    let n_pieces : ℕ := Nat.floor (max M_var 0) + 1
    -- Covering constant for a single piece in Case 1 or Case 2:
    let K_case1 : ℝ := 4 * (k : ℝ) ^ 2 * K_A / (lam ^ 2 * a)
    let C_case1 : ℕ := Nat.ceil (max K_case1 0) + 1
    let K_cross : ℝ := 8 * (k : ℝ) / lam
    let C_cross : ℕ := Nat.ceil (max K_cross 0) + 1
    let C_piece : ℕ := max C_case1 ((2 * (k * k) + 1) * max (max 1 C_cross) (C_sub M_case2))
    let C_subint : ℕ :=
      max (Nat.ceil (max (max 1 (T₀ * N₀ / a)) 0) + 1)
        (max (C_sub M_diam) (n_pieces * C_piece))
    let n_time : ℕ := Nat.ceil (max (1 / T₀) 0) + 1
    -- Final covering constant `C`:
    refine ⟨n_time * C_subint, ?_⟩
    intro S p Q hSL₀ hQ hp hg hB hreg i j hij
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos ha (mul_pos S.hN (sq_pos_of_pos hQ))) hp
    have hlen_pos : 0 < p / Q := div_pos hp_pos hQ
    -- Core proof on a single subinterval `S'` satisfying either `L₀ = G = 0` or `|J'| ≤ T₀`.
    have hcore : ∀ (S' : GroupSystem k),
        S'.N = S.N → S'.L₀ = L₀ →
        (∀ l, ∀ t ∈ S'.J, ‖S'.g l t‖ ≤ G * S'.N ^ (-(1 / 3 : ℝ))) →
        (∀ l, ∫ t in S'.t₀..S'.t₁, ‖S'.B l t‖ ≤ M * Q) →
        ((L₀ = 0 ∧ G = 0) ∨ (S'.t₁ - S'.t₀ ≤ T₀ ∧ a * S'.N ^ (-(1 / 3 : ℝ)) ≤ Q)) →
        ∀ a₀ b₀ : Fin k, a₀ ≠ b₀ → CoveredByIntervals (S'.visitSet p Q a₀ b₀) C_subint (p / Q) := by
      intro S' hSN hSL₀' hg' hB' hreg' a₀ b₀ hab₀
      -- Helper to pass regularity to subsystems of `S'`.
      have hreg_sub : ∀ (a₁ b₁ : ℝ), a₁ ≤ b₁ → a₁ ∈ S'.J → b₁ ∈ S'.J →
          ((L₀ = 0 ∧ G = 0) ∨ (b₁ - a₁ ≤ 1 ∧ a * S'.N ^ (-(1 / 3 : ℝ)) ≤ Q)) := by
        intro a₁ b₁ _ ha₁ hb₁
        rcases hreg' with h0 | ⟨hlen, hQa⟩
        · exact Or.inl h0
        · right
          refine ⟨?_, hQa⟩
          have : b₁ - a₁ ≤ S'.t₁ - S'.t₀ := by linarith [ha₁.1, hb₁.2]
          linarith
      -- Step 2a: If not `(L₀ = 0 ∧ G = 0)` and (`T₀ * Q ≤ p` or `S'.N * Q ^ 3 < N₀`), trivial cover!
      by_cases htriv : ¬(L₀ = 0 ∧ G = 0) ∧ (T₀ * Q ≤ p ∨ S'.N * Q ^ 3 < N₀)
      · rcases hreg' with h0 | ⟨hlen, _⟩
        · exact absurd h0 htriv.1
        · have hcov_all : S'.t₁ - S'.t₀ ≤ max 1 (T₀ * N₀ / a) * (p / Q) := by
            rcases htriv.2 with hpbig | hQsmall
            · have h1 : T₀ ≤ p / Q := (le_div_iff₀ hQ).mpr hpbig
              have h2 : (1 : ℝ) ≤ max 1 (T₀ * N₀ / a) := le_max_left _ _
              nlinarith
            · have h1 : a / (S'.N * Q ^ 3) ≤ p / Q := by
                have := div_le_div_of_nonneg_right (hSN ▸ hp) hQ.le
                have hcalc : a / (S'.N * Q ^ 2) / Q = a / (S'.N * Q ^ 3) := by
                  field_simp [ne_of_gt S'.hN, ne_of_gt hQ]
                rwa [hcalc] at this
              have h2 : T₀ ≤ (T₀ * N₀ / a) * (p / Q) := by
                have h3 : a / N₀ ≤ a / (S'.N * Q ^ 3) :=
                  div_le_div_of_nonneg_left ha.le (mul_pos S'.hN (pow_pos hQ 3)) hQsmall.le
                have h4 : a / N₀ ≤ p / Q := h3.trans h1
                have h5 : (T₀ * N₀ / a) * (a / N₀) = T₀ := by
                  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le one_pos hN₀_ge1
                  field_simp [ne_of_gt ha, ne_of_gt hN₀_pos]
                have h6 : 0 ≤ T₀ * N₀ / a := by
                  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le one_pos hN₀_ge1
                  positivity
                nlinarith
              have h7 : T₀ * N₀ / a ≤ max 1 (T₀ * N₀ / a) := le_max_right _ _
              nlinarith
          have hcov := CoveredByIntervals.Icc_of_le_mul S'.ht hlen_pos hcov_all
          refine (hcov.mono_set (Set.sep_subset S'.J _)).mono_card ?_
          exact le_max_left _ _
      -- Now either `L₀ = 0 ∧ G = 0`, or (`p < T₀ * Q ∧ N₀ ≤ S'.N * Q ^ 3 ∧ |J'| ≤ T₀`).
      let g_b : ℝ := G * S'.N ^ (-(1 / 3 : ℝ))
      have hg_b_nn : 0 ≤ g_b := mul_nonneg hG (Real.rpow_nonneg S'.hN.le _)
      -- Deduce the smallness bounds on `g_b` and `N g_b^4 |J'|` in BOTH branches.
      have hsmall :
          2 * g_b ≤ Q / 2 ∧
          2 * g_b ≤ lam * Q / (4 * (k : ℝ)) ∧
          S'.N * g_b ^ 4 * (S'.t₁ - S'.t₀) ≤ Q := by
        by_cases h0 : L₀ = 0 ∧ G = 0
        · have hgb0 : g_b = 0 := by simp [g_b, h0.2]
          rw [hgb0]
          refine ⟨by linarith, by rw [mul_zero]; positivity, by simp [hQ.le]⟩
        · have hnot_triv : p < T₀ * Q ∧ N₀ ≤ S'.N * Q ^ 3 := by
            by_contra hc
            apply htriv
            refine ⟨h0, ?_⟩
            by_cases hp1 : T₀ * Q ≤ p
            · exact Or.inl hp1
            · push Not at hp1
              right
              by_contra hge; push Not at hge
              exact hc ⟨hp1, hge⟩
          rcases hreg' with h0' | ⟨hlen, _⟩
          · exact absurd h0' h0
          · have hNQ3 := hnot_triv.2
            have h1 : g_b ≤ (1 / 4 : ℝ) * Q := by
              refine g_bound_of_NQ3 hG S'.hN hQ (by norm_num) ?_
              have hle : (G / (1 / 4 : ℝ)) ^ 3 = (4 * G) ^ 3 := by ring
              rw [hle]
              exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNQ3))
            have h2 : g_b ≤ (lam / (8 * (k : ℝ))) * Q := by
              refine g_bound_of_NQ3 hG S'.hN hQ (by positivity) ?_
              have hle : (G / (lam / (8 * (k : ℝ)))) ^ 3 = (8 * (k : ℝ) * G / lam) ^ 3 := by
                field_simp [ne_of_gt hlam_pos, ne_of_gt hk_pos]
              rw [hle]
              exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNQ3))
            have h3 : S'.N * g_b ^ 4 * (S'.t₁ - S'.t₀) ≤ Q := by
              refine Ng4_bound_of_NQ3 hG S'.hN hQ (sub_nonneg.mpr S'.ht) (hlen.trans hT₀_le1) ?_
              exact (le_max_left _ _).trans ((le_max_right _ _).trans hNQ3)
            refine ⟨by linarith, ?_, h3⟩
            have : 2 * ((lam / (8 * (k : ℝ))) * Q) = lam * Q / (4 * (k : ℝ)) := by
              field_simp [ne_of_gt hk_pos]; ring
            linarith
      -- Compute `Y = max_{J', i, j} ‖u_i - u_j‖` and `U = max Q Y`.
      obtain ⟨Y, hY_nn, hY_le, iY, jY, tY, htY_mem, htY_eq⟩ :=
        exists_max_uDiff (by omega : 1 ≤ k) S'
      let U : ℝ := max Q Y
      have hU_geQ : Q ≤ U := le_max_left _ _
      have hU_geY : Y ≤ U := le_max_right _ _
      have hU_pos : 0 < U := lt_of_lt_of_le hQ hU_geQ
      have hv_le_2U : ∀ l₁ l₂ : Fin k, ∀ t ∈ S'.J, ‖S'.v l₁ t - S'.v l₂ t‖ ≤ 2 * U := by
        intro l₁ l₂ t ht
        rw [S'.hv_eq l₁ t ht, S'.hv_eq l₂ t ht]
        have hrew : (S'.u l₁ t + S'.g l₁ t) - (S'.u l₂ t + S'.g l₂ t) =
            (S'.u l₁ t - S'.u l₂ t) + (S'.g l₁ t - S'.g l₂ t) := by abel
        rw [hrew]
        calc ‖(S'.u l₁ t - S'.u l₂ t) + (S'.g l₁ t - S'.g l₂ t)‖
            ≤ ‖S'.u l₁ t - S'.u l₂ t‖ + ‖S'.g l₁ t - S'.g l₂ t‖ := norm_add_le _ _
          _ ≤ Y + (‖S'.g l₁ t‖ + ‖S'.g l₂ t‖) := add_le_add (hY_le l₁ l₂ t ht) (norm_sub_le _ _)
          _ ≤ Y + (g_b + g_b) := by linarith [hg' l₁ t ht, hg' l₂ t ht]
          _ ≤ 2 * U := by linarith [hsmall.1]
      -- Step 2b: Diameter reduction (when not `L₀ = G = 0`).
      by_cases hdiam : ¬(L₀ = 0 ∧ G = 0) ∧
          ∃ (tD : ℝ) (iD jD : Fin k), tD ∈ S'.J ∧ 10 * (k : ℝ) * T₀ * U ≤ ‖S'.x jD tD - S'.x iD tD‖
      · rcases hdiam with ⟨hnot0, tD, iD, jD, htD_mem, hdist⟩
        have hnot_triv : p < T₀ * Q ∧ N₀ ≤ S'.N * Q ^ 3 := by
          by_contra hc
          apply htriv
          refine ⟨hnot0, ?_⟩
          by_cases hp1 : T₀ * Q ≤ p
          · exact Or.inl hp1
          · push Not at hp1
            right
            by_contra hge; push Not at hge
            exact hc ⟨hp1, hge⟩
        rcases hreg' with h0' | ⟨hlen, _⟩
        · exact absurd h0' hnot0
        · obtain ⟨e, S₁, S₂, he_norm, hS₁, hS₂, hdisj, huniv, hgap⟩ :=
            exists_gap_partition hk2 (fun l => S'.x l tD) (by positivity) ⟨iD, jD, hdist⟩
          have hsep_all : ∀ l₁ ∈ S₁, ∀ l₂ ∈ S₂, ∀ t ∈ S'.J, T₀ * U ≤ ‖S'.x l₁ t - S'.x l₂ t‖ := by
            intro l₁ hl₁ l₂ hl₂ t ht
            have hgap_l : 10 * T₀ * U ≤ inner ℝ (S'.x l₂ tD - S'.x l₁ tD) e := by
              have h1 := hgap l₁ hl₁ l₂ hl₂
              have h2 : 10 * T₀ * U ≤ 10 * (k : ℝ) * T₀ * U / ((k : ℝ) - 1) := by
                rw [le_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) - 1)]
                nlinarith [mul_pos hT₀_pos hU_pos]
              exact h2.trans h1
            have hdrift : ‖(S'.x l₂ t - S'.x l₁ t) - (S'.x l₂ tD - S'.x l₁ tD)‖ ≤ 2 * T₀ * U := by
              rcases le_total tD t with hle | hle
              · rw [S'.hx_sub_int l₂ l₁ hle htD_mem ht]
                calc ‖∫ s in tD..t, (S'.v l₂ s - S'.v l₁ s)‖
                    ≤ ∫ s in tD..t, ‖S'.v l₂ s - S'.v l₁ s‖ :=
                      intervalIntegral.norm_integral_le_integral_norm hle
                  _ ≤ ∫ _s in tD..t, (2 * U) := by
                      refine intervalIntegral.integral_mono_on hle
                        (((S'.hv_intervalIntegrable l₂ hle htD_mem ht).sub
                          (S'.hv_intervalIntegrable l₁ hle htD_mem ht)).norm)
                        intervalIntegrable_const fun s hs =>
                          hv_le_2U l₂ l₁ s (Icc_subset_Icc htD_mem.1 ht.2 hs)
                  _ = (t - tD) * (2 * U) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
                  _ ≤ 2 * T₀ * U := by
                      have hdt : t - tD ≤ T₀ := by linarith [htD_mem.1, ht.2]
                      nlinarith
              · have hrev : (S'.x l₂ t - S'.x l₁ t) - (S'.x l₂ tD - S'.x l₁ tD) =
                    -((S'.x l₂ tD - S'.x l₁ tD) - (S'.x l₂ t - S'.x l₁ t)) := by abel
                rw [hrev, norm_neg, S'.hx_sub_int l₂ l₁ hle ht htD_mem]
                calc ‖∫ s in t..tD, (S'.v l₂ s - S'.v l₁ s)‖
                    ≤ ∫ s in t..tD, ‖S'.v l₂ s - S'.v l₁ s‖ :=
                      intervalIntegral.norm_integral_le_integral_norm hle
                  _ ≤ ∫ _s in t..tD, (2 * U) := by
                      refine intervalIntegral.integral_mono_on hle
                        (((S'.hv_intervalIntegrable l₂ hle ht htD_mem).sub
                          (S'.hv_intervalIntegrable l₁ hle ht htD_mem)).norm)
                        intervalIntegrable_const fun s hs =>
                          hv_le_2U l₂ l₁ s (Icc_subset_Icc ht.1 htD_mem.2 hs)
                  _ = (tD - t) * (2 * U) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
                  _ ≤ 2 * T₀ * U := by
                      have hdt : tD - t ≤ T₀ := by linarith [ht.1, htD_mem.2]
                      nlinarith
            have hproj : ‖S'.x l₂ t - S'.x l₁ t‖ ≥ 8 * T₀ * U := by
              have h1 : inner ℝ (S'.x l₂ t - S'.x l₁ t) e ≥
                  inner ℝ (S'.x l₂ tD - S'.x l₁ tD) e -
                  ‖(S'.x l₂ t - S'.x l₁ t) - (S'.x l₂ tD - S'.x l₁ tD)‖ := by
                have hcs := abs_real_inner_le_norm
                  ((S'.x l₂ t - S'.x l₁ t) - (S'.x l₂ tD - S'.x l₁ tD)) e
                rw [he_norm, mul_one, inner_sub_left] at hcs
                linarith [neg_abs_le (inner ℝ (S'.x l₂ t - S'.x l₁ t) e -
                  inner ℝ (S'.x l₂ tD - S'.x l₁ tD) e)]
              have h2 : inner ℝ (S'.x l₂ t - S'.x l₁ t) e ≤ ‖S'.x l₂ t - S'.x l₁ t‖ := by
                have := real_inner_le_norm (S'.x l₂ t - S'.x l₁ t) e
                rwa [he_norm, mul_one] at this
              linarith
            rw [norm_sub_rev]
            nlinarith [mul_pos hT₀_pos hU_pos]
          have hcov := splitting_rule S' hQ (by positivity : (0 : ℝ) ≤ 1 / T₀) hB'
            hS₁ hS₂ hdisj huniv
            (fun l₁ hl₁ l₂ hl₂ t ht => lt_of_lt_of_le hnot_triv.1
              ((mul_le_mul_of_nonneg_left hU_geQ hT₀_pos.le).trans (hsep_all l₁ hl₁ l₂ hl₂ t ht)))
            (fun l₁ hl₁ l₂ hl₂ hsim => by
              have hint_l : IntervalIntegrable (fun t => (S'.r l₁ l₂ t ^ 2)⁻¹) volume S'.t₀ S'.t₁ := by
                refine ContinuousOn.intervalIntegrable_of_Icc S'.ht ?_
                exact (((S'.hx_cont l₁).sub (S'.hx_cont l₂)).norm.pow 2).inv₀ fun t ht =>
                  pow_ne_zero 2 (ne_of_gt (S'.hsep l₁ l₂ hsim.1 hsim.2 t ht))
              have hle := intervalIntegral.integral_mono_on S'.ht hint_l intervalIntegrable_const
                fun t ht => inv_anti₀ (pow_pos (mul_pos hT₀_pos hU_pos) 2)
                  (pow_le_pow_left₀ (mul_pos hT₀_pos hU_pos).le (hsep_all l₁ hl₁ l₂ hl₂ t ht) 2)
              simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
              have hNQ3_ge1 : 1 ≤ S'.N * Q ^ 3 := hN₀_ge1.trans hnot_triv.2
              have h1 : S'.N⁻¹ * ((S'.t₁ - S'.t₀) * ((T₀ * U) ^ 2)⁻¹) ≤ (1 / T₀) * Q := by
                have hSN_pos := S'.hN
                have hTU_pos : 0 < T₀ * U := mul_pos hT₀_pos hU_pos
                have hstep1 : S'.N⁻¹ * ((S'.t₁ - S'.t₀) * ((T₀ * U) ^ 2)⁻¹) ≤
                    S'.N⁻¹ * (T₀ * ((T₀ * U) ^ 2)⁻¹) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hlen (inv_nonneg.mpr (sq_nonneg _)))
                    (inv_nonneg.mpr hSN_pos.le)
                have hstep2 : S'.N⁻¹ * (T₀ * ((T₀ * U) ^ 2)⁻¹) = 1 / (S'.N * T₀ * U ^ 2) := by
                  field_simp [ne_of_gt hSN_pos, ne_of_gt hT₀_pos, ne_of_gt hU_pos]
                rw [hstep2] at hstep1
                have hstep3 : 1 / (S'.N * T₀ * U ^ 2) ≤ (1 / T₀) * Q := by
                  rw [div_le_iff₀ (by positivity)]
                  have hUQ2 : Q ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hQ.le hU_geQ 2
                  have : 1 ≤ S'.N * Q * U ^ 2 := by
                    calc (1 : ℝ) ≤ S'.N * Q ^ 3 := hNQ3_ge1
                      _ = S'.N * Q * Q ^ 2 := by ring
                      _ ≤ S'.N * Q * U ^ 2 := mul_le_mul_of_nonneg_left hUQ2 (mul_pos hSN_pos hQ).le
                  have hcalc : (1 / T₀) * Q * (S'.N * T₀ * U ^ 2) = S'.N * Q * U ^ 2 := by
                    field_simp [ne_of_gt hT₀_pos]
                  linarith
                exact hstep1.trans hstep3
              exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr S'.hN.le)).trans h1)
            (fun m hm S'' ht₀'' ht₁'' hN'' hL₀'' hg'' hB'' =>
              hC_sub_works M_diam hM_diam_nn m hm S'' p Q (hL₀''.trans hSL₀') hQ (by rw [hN'', hSN]; exact hp)
                (fun l t ht => by
                  rcases hg'' l with ⟨l₀, hl₀⟩
                  rw [hl₀ t ht, hN'']
                  have ht' : t ∈ S'.J := by
                    change t ∈ Icc S'.t₀ S'.t₁
                    rw [← ht₀'', ← ht₁'']
                    exact ht
                  exact hg' l₀ t ht')
                hB''
                (by
                  rw [ht₀'', ht₁'', hN'']
                  exact hreg_sub S'.t₀ S'.t₁ S'.ht ⟨le_rfl, S'.ht⟩ ⟨S'.ht, le_rfl⟩))
            a₀ b₀ hab₀
          exact hcov.mono_card ((le_max_left _ _).trans (le_max_right _ _))
      -- Otherwise, the diameter is bounded by `10 k T₀ U` (or `L₀ = 0`), giving the `F` bound!
      let f_const : ℝ := 10 * (k : ℝ) * L₀ * T₀ * U
      have hf_bound : ∀ l₁ l₂ : Fin k, ∀ t ∈ S'.J, ‖S'.F l₁ t - S'.F l₂ t‖ ≤ f_const := by
        intro l₁ l₂ t ht
        by_cases h0 : L₀ = 0 ∧ G = 0
        · have h1 := S'.hF_lip l₁ l₂ t ht
          rw [hSL₀', h0.1, zero_mul] at h1
          have : f_const = 0 := by simp [f_const, h0.1]
          linarith
        · have hle_diam : ‖S'.x l₁ t - S'.x l₂ t‖ ≤ 10 * (k : ℝ) * T₀ * U := by
            by_contra hlt
            push Not at hlt
            exact hdiam ⟨h0, t, l₂, l₁, ht, hlt.le⟩
          have h1 := S'.hF_lip l₁ l₂ t ht
          rw [hSL₀'] at h1
          calc ‖S'.F l₁ t - S'.F l₂ t‖
              ≤ L₀ * ‖S'.x l₁ t - S'.x l₂ t‖ := h1
            _ ≤ L₀ * (10 * (k : ℝ) * T₀ * U) := mul_le_mul_of_nonneg_left hle_diam hL₀
            _ = f_const := by ring
      -- Bound `Φ = ∫_J' (f_const + ∑ ‖B_l‖)`.
      let Φ : ℝ := ∫ t in S'.t₀..S'.t₁, (f_const + ∑ l : Fin k, ‖S'.B l t‖)
      have hB_norm_int : IntervalIntegrable (fun t => ∑ l : Fin k, ‖S'.B l t‖) volume S'.t₀ S'.t₁ :=
        intervalIntegrable_finset_sum_real Finset.univ fun l _ => (S'.hB_int l).norm
      have hΦ_le : Φ ≤ 10 * (k : ℝ) * L₀ * T₀ ^ 2 * U + (k : ℝ) * M * Q := by
        have hsum_int : ∫ t in S'.t₀..S'.t₁, (∑ l : Fin k, ‖S'.B l t‖) =
            ∑ l : Fin k, ∫ t in S'.t₀..S'.t₁, ‖S'.B l t‖ :=
          integral_finset_sum_real Finset.univ fun l _ => (S'.hB_int l).norm
        have hΦ_eq : Φ = (S'.t₁ - S'.t₀) * f_const + ∑ l : Fin k, ∫ t in S'.t₀..S'.t₁, ‖S'.B l t‖ := by
          unfold Φ
          rw [intervalIntegral.integral_add intervalIntegrable_const hB_norm_int,
            intervalIntegral.integral_const, smul_eq_mul, hsum_int]
        rw [hΦ_eq]
        have hBsum : ∑ l : Fin k, ∫ t in S'.t₀..S'.t₁, ‖S'.B l t‖ ≤ (k : ℝ) * M * Q := by
          calc ∑ l : Fin k, ∫ t in S'.t₀..S'.t₁, ‖S'.B l t‖
              ≤ ∑ _l : Fin k, M * Q := Finset.sum_le_sum fun l _ => hB' l
            _ = (k : ℝ) * M * Q := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have hf_term : (S'.t₁ - S'.t₀) * f_const ≤ 10 * (k : ℝ) * L₀ * T₀ ^ 2 * U := by
          rcases hreg' with ⟨hL0, _⟩ | ⟨hlen, _⟩
          · simp [f_const, hL0]
          · have hf_nn : 0 ≤ f_const := by positivity
            calc (S'.t₁ - S'.t₀) * f_const
                ≤ T₀ * f_const := mul_le_mul_of_nonneg_right hlen hf_nn
              _ = 10 * (k : ℝ) * L₀ * T₀ ^ 2 * U := by unfold f_const; ring
        linarith
      -- Step 3 bounds (`virial_A_bound`, `H_osc_bound`, `uDiff_variation_bound`, `potDeriv_integral_bound`).
      have hA_raw := S'.virial_A_bound hY_nn hg_b_nn hY_le hg' intervalIntegrable_const hf_bound
      have hA_le : S'.A_val ≤ K_A * U := by
        have hL₀T₀_k : 10 * (k : ℝ) * L₀ * T₀ ^ 2 ≤ 1 := by
          have hk1 : (1 : ℝ) ≤ k := by linarith
          have hnn : 0 ≤ 10 * (k : ℝ) * L₀ * T₀ ^ 2 := by positivity
          have h1 : 10 * (k : ℝ) * L₀ * T₀ ^ 2 ≤ 10 * (k : ℝ) ^ 2 * L₀ * T₀ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hk1 hnn
            linarith [show 10 * (k : ℝ) * L₀ * T₀ ^ 2 * (k : ℝ) = 10 * (k : ℝ) ^ 2 * L₀ * T₀ ^ 2 by ring]
          linarith
        have hΦ_U1 : 10 * (k : ℝ) * L₀ * T₀ ^ 2 * U ≤ U := by
          have := mul_le_mul_of_nonneg_right hL₀T₀_k hU_pos.le
          linarith
        have hΦ_U2 : (k : ℝ) * M * Q ≤ (k : ℝ) * M * U :=
          mul_le_mul_of_nonneg_left hU_geQ (by positivity)
        have h1 : Y + Φ + S'.N * g_b ^ 4 * (S'.t₁ - S'.t₀) ≤ (3 + (k : ℝ) * M) * U := by
          linarith [hsmall.2.2]
        have hk2_nn : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
        calc S'.A_val ≤ (k : ℝ) ^ 2 * (Y + Φ + S'.N * g_b ^ 4 * (S'.t₁ - S'.t₀)) := hA_raw
          _ ≤ (k : ℝ) ^ 2 * ((3 + (k : ℝ) * M) * U) := mul_le_mul_of_nonneg_left h1 hk2_nn
          _ = K_A * U := by unfold K_A; ring
      -- Step 4: Lower bound `c_E * U ^ 2 ≤ S'.H_val t` at every visit time `t ∈ S'.visitSet p Q a₀ b₀`.
      have hH_visit : ∀ t ∈ S'.visitSet p Q a₀ b₀, c_E * U ^ 2 ≤ S'.H_val t := by
        intro t ht
        by_cases hUbig : H₀ * Q < U
        · -- `U > H₀ Q`, so `Y = U` and `H ≥ U² / 8 ≥ c_E U²` everywhere on `J'`.
          have hQltU : Q < U := lt_of_le_of_lt (by nlinarith) hUbig
          have hY_eq_U : Y = U := by
            rcases max_choice Q Y with h | h
            · exfalso; change U = Q at h; linarith
            · exact h.symm
          have hHtY : U ^ 2 / 4 ≤ S'.H_val tY := by
            have h1 := S'.norm_u_sub_sq_le_four_H iY jY tY
            rw [htY_eq, hY_eq_U] at h1
            linarith
          have hosc := S'.H_osc_bound hY_nn hg_b_nn hY_le hg' intervalIntegrable_const hf_bound htY_mem ht.1
          have hosc_le : |S'.H_val t - S'.H_val tY| ≤ U ^ 2 / 8 := by
            have h1 : (k : ℝ) * Y * Φ ≤ (1 / 16 : ℝ) * U ^ 2 + (k : ℝ) ^ 2 * M * U * Q := by
              rw [hY_eq_U]
              have hkU_nn : 0 ≤ (k : ℝ) * U := by positivity
              have h2 : (k : ℝ) * U * Φ ≤
                  (10 * (k : ℝ) ^ 2 * L₀ * T₀ ^ 2) * U ^ 2 + (k : ℝ) ^ 2 * M * U * Q := by
                calc (k : ℝ) * U * Φ
                    ≤ (k : ℝ) * U * (10 * (k : ℝ) * L₀ * T₀ ^ 2 * U + (k : ℝ) * M * Q) :=
                      mul_le_mul_of_nonneg_left hΦ_le hkU_nn
                  _ = (10 * (k : ℝ) ^ 2 * L₀ * T₀ ^ 2) * U ^ 2 + (k : ℝ) ^ 2 * M * U * Q := by ring
              have h3 : (10 * (k : ℝ) ^ 2 * L₀ * T₀ ^ 2) * U ^ 2 ≤ (1 / 16 : ℝ) * U ^ 2 :=
                mul_le_mul_of_nonneg_right hL₀T₀ (sq_nonneg U)
              linarith
            have h2 : 2 * g_b * S'.A_val ≤ K_A * U * Q := by
              have hA_nn := S'.A_val_nonneg
              have hgb_le : 2 * g_b ≤ Q := by linarith [hsmall.1]
              calc 2 * g_b * S'.A_val ≤ Q * (K_A * U) :=
                    mul_le_mul hgb_le hA_le hA_nn hQ.le
                _ = K_A * U * Q := by ring
            have h3 : K_H * U * Q ≤ (1 / 16 : ℝ) * U ^ 2 := by
              have hH0_big : 16 * K_H ≤ H₀ := by
                have : 16 * K_H + 1 ≤ H₀ := le_max_right _ _
                linarith
              have h4 : 16 * K_H * Q ≤ U :=
                (mul_le_mul_of_nonneg_right hH0_big hQ.le).trans hUbig.le
              have h5 : 16 * K_H * Q * U ≤ U * U :=
                mul_le_mul_of_nonneg_right h4 hU_pos.le
              linarith [show U * U = U ^ 2 by ring,
                show 16 * K_H * Q * U = 16 * (K_H * U * Q) by ring]
            have hcomb : (k : ℝ) * Y * Φ + 2 * g_b * S'.A_val ≤ (1 / 16 : ℝ) * U ^ 2 + K_H * U * Q := by
              have : K_H * U * Q = (k : ℝ) ^ 2 * M * U * Q + K_A * U * Q := by unfold K_H; ring
              linarith
            linarith
          have hHt_ge : U ^ 2 / 8 ≤ S'.H_val t := by
            linarith [neg_abs_le (S'.H_val t - S'.H_val tY)]
          have hcU : c_E * U ^ 2 ≤ (1 / 8 : ℝ) * U ^ 2 :=
            mul_le_mul_of_nonneg_right hc_E_le (sq_nonneg U)
          linarith
        · -- `U ≤ H₀ Q`.
          push Not at hUbig
          have hQ2 : c_E * U ^ 2 ≤ Q ^ 2 / 16 := by
            have hU2 : U ^ 2 ≤ H₀ ^ 2 * Q ^ 2 := by
              have : U ^ 2 ≤ (H₀ * Q) ^ 2 := pow_le_pow_left₀ hU_pos.le hUbig 2
              linarith [mul_pow H₀ Q 2]
            unfold c_E
            rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : (0 : ℝ) < 16 * H₀ ^ 2)]
            linarith
          rcases ht.2.2 with hv_big | ⟨hsim, hclose⟩
          · -- `‖v a₀ t - v b₀ t‖ ≥ Q`, so `‖u a₀ t - u b₀ t‖ ≥ Q / 2`, hence `H ≥ Q² / 16`.
            have hu_big : Q / 2 ≤ ‖S'.u a₀ t - S'.u b₀ t‖ := by
              rw [S'.hv_eq a₀ t ht.1, S'.hv_eq b₀ t ht.1] at hv_big
              have hrew : (S'.u a₀ t + S'.g a₀ t) - (S'.u b₀ t + S'.g b₀ t) =
                  (S'.u a₀ t - S'.u b₀ t) + (S'.g a₀ t - S'.g b₀ t) := by abel
              rw [hrew] at hv_big
              have htri := norm_add_le (S'.u a₀ t - S'.u b₀ t) (S'.g a₀ t - S'.g b₀ t)
              have hg_tri : ‖S'.g a₀ t - S'.g b₀ t‖ ≤ 2 * g_b := by
                calc ‖S'.g a₀ t - S'.g b₀ t‖
                    ≤ ‖S'.g a₀ t‖ + ‖S'.g b₀ t‖ := norm_sub_le _ _
                  _ ≤ g_b + g_b := add_le_add (hg' a₀ t ht.1) (hg' b₀ t ht.1)
                  _ = 2 * g_b := by ring
              linarith [hsmall.1]
            have hH4 := S'.norm_u_sub_sq_le_four_H a₀ b₀ t
            have hsq : (Q / 2) ^ 2 ≤ ‖S'.u a₀ t - S'.u b₀ t‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hu_big 2
            linarith
          · -- `a₀ ~ b₀` and `N Q² r_{a₀ b₀} ≤ 1`, so `S_1 / N ≥ Q² ≥ Q² / 16`.
            have hr_pos : 0 < S'.r a₀ b₀ t := S'.hsep a₀ b₀ hsim.1 hsim.2 t ht.1
            have hS1_ge : (S'.r a₀ b₀ t)⁻¹ ≤ S'.S_nu 1 t := by
              have hne_pair : (a₀, b₀) ≠ (b₀, a₀) := fun h => hab₀ (congrArg Prod.fst h)
              have hsub : ({(a₀, b₀), (b₀, a₀)} : Finset (Fin k × Fin k)) ⊆ S'.simPairs := by
                intro q hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl
                · exact S'.mem_simPairs.mpr hsim
                · exact S'.mem_simPairs.mpr (S'.sim_symm hsim)
              have hle := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun q : Fin k × Fin k => (S'.r q.1 q.2 t ^ 1)⁻¹) hsub
                fun q _ _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg (S'.x q.1 t - S'.x q.2 t)) 1)
              rw [Finset.sum_pair hne_pair] at hle
              have hrev : S'.r b₀ a₀ t = S'.r a₀ b₀ t := norm_sub_rev _ _
              unfold GroupSystem.S_nu
              simp only [pow_one, hrev] at hle ⊢
              linarith
            have hpot_ge : Q ^ 2 ≤ S'.N⁻¹ * S'.S_nu 1 t := by
              have h1 : Q ^ 2 ≤ (S'.N * S'.r a₀ b₀ t)⁻¹ := by
                rw [le_inv_comm₀ (pow_pos hQ 2) (mul_pos S'.hN hr_pos)]
                rw [inv_eq_one_div, le_div_iff₀ (pow_pos hQ 2)]
                have hclose' : S'.N * Q ^ 2 * S'.r a₀ b₀ t ≤ 1 := hclose
                linarith
              have h2 : (S'.N * S'.r a₀ b₀ t)⁻¹ = S'.N⁻¹ * (S'.r a₀ b₀ t)⁻¹ := mul_inv _ _
              rw [h2] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left hS1_ge (inv_nonneg.mpr S'.hN.le))
            have hkin_nn : 0 ≤ (1 / 2 : ℝ) * ∑ l : Fin k, ‖S'.u l t - S'.uMean t‖ ^ 2 :=
              mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            unfold GroupSystem.H_val
            linarith [sq_nonneg Q]
      -- Step 5: Oscillation partition using `Ψ`.
      let Ψ : ℝ → ℝ := fun t =>
        (4 * (k : ℝ) / (lam * U)) * (∑ q : Fin k × Fin k, ∫ s in S'.t₀..t, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖) +
        (2 / (lam * U ^ 2)) * ∫ s in S'.t₀..t, |S'.potDeriv s|
      have hΨ_cont : ContinuousOn Ψ S'.J := by
        have hu_cont : ∀ q : Fin k × Fin k,
            ContinuousOn (fun t => ∫ s in S'.t₀..t, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖) S'.J := by
          intro q
          have h1 := intervalIntegral.continuousOn_primitive_interval'
            ((S'.uDeriv_intervalIntegrable q.1).sub (S'.uDeriv_intervalIntegrable q.2)).norm left_mem_uIcc
          rwa [uIcc_of_le S'.ht] at h1
        have hsum_cont : ContinuousOn
            (fun t => ∑ q : Fin k × Fin k, ∫ s in S'.t₀..t, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖) S'.J := by
          classical
          have h : ∀ s : Finset (Fin k × Fin k),
              ContinuousOn (fun t => ∑ q ∈ s, ∫ τ in S'.t₀..t, ‖S'.uDeriv q.1 τ - S'.uDeriv q.2 τ‖) S'.J := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [continuousOn_const]
            | insert c s hc ih =>
              have h3 : ContinuousOn (fun t =>
                  (∫ τ in S'.t₀..t, ‖S'.uDeriv c.1 τ - S'.uDeriv c.2 τ‖) +
                  ∑ q ∈ s, ∫ τ in S'.t₀..t, ‖S'.uDeriv q.1 τ - S'.uDeriv q.2 τ‖) S'.J :=
                (hu_cont c).add ih
              simpa only [Finset.sum_insert hc] using h3
          exact h Finset.univ
        have hpot_cont : ContinuousOn (fun t => ∫ s in S'.t₀..t, |S'.potDeriv s|) S'.J := by
          have hpi : IntervalIntegrable (fun s => |S'.potDeriv s|) volume S'.t₀ S'.t₁ :=
            S'.potDeriv_continuousOn.abs.intervalIntegrable_of_Icc S'.ht
          have h1 := intervalIntegral.continuousOn_primitive_interval' hpi left_mem_uIcc
          rwa [uIcc_of_le S'.ht] at h1
        exact (continuousOn_const.mul hsum_cont).add (continuousOn_const.mul hpot_cont)
      have hΨ_mono : MonotoneOn Ψ S'.J := by
        intro s₁ hs₁ s₂ hs₂ h12
        have hu_mono : ∀ q : Fin k × Fin k,
            ∫ τ in S'.t₀..s₁, ‖S'.uDeriv q.1 τ - S'.uDeriv q.2 τ‖ ≤
            ∫ τ in S'.t₀..s₂, ‖S'.uDeriv q.1 τ - S'.uDeriv q.2 τ‖ := by
          intro q
          rw [intervalIntegral.integral_of_le hs₁.1, intervalIntegral.integral_of_le hs₂.1]
          exact setIntegral_mono_set
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs₂.1).mp
              (((S'.uDeriv_intervalIntegrable q.1).sub (S'.uDeriv_intervalIntegrable q.2)).norm.mono_set
                (by rw [uIcc_of_le hs₂.1, uIcc_of_le S'.ht]; exact Icc_subset_Icc le_rfl hs₂.2)))
            (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => norm_nonneg _)
            (Filter.Eventually.of_forall (Ioc_subset_Ioc_right h12))
        have hpot_mono :
            ∫ τ in S'.t₀..s₁, |S'.potDeriv τ| ≤ ∫ τ in S'.t₀..s₂, |S'.potDeriv τ| := by
          rw [intervalIntegral.integral_of_le hs₁.1, intervalIntegral.integral_of_le hs₂.1]
          exact setIntegral_mono_set
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs₂.1).mp
              ((S'.potDeriv_continuousOn.abs.intervalIntegrable_of_Icc S'.ht).mono_set
                (by rw [uIcc_of_le hs₂.1, uIcc_of_le S'.ht]; exact Icc_subset_Icc le_rfl hs₂.2)))
            (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => abs_nonneg _)
            (Filter.Eventually.of_forall (Ioc_subset_Ioc_right h12))
        unfold Ψ
        have hc1 : 0 ≤ 4 * (k : ℝ) / (lam * U) := by positivity
        have hc2 : 0 ≤ 2 / (lam * U ^ 2) := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hu_mono q) hc1)
          (mul_le_mul_of_nonneg_left hpot_mono hc2)
      have hΨ0 : Ψ S'.t₀ = 0 := by simp [Ψ]
      have hΨ1 : Ψ S'.t₁ ≤ M_var := by
        have hΦ_le_U : Φ ≤ (1 + (k : ℝ) * M) * U := by
          have hL₀T₀_k : 10 * (k : ℝ) * L₀ * T₀ ^ 2 ≤ 1 := by
            have hk1 : (1 : ℝ) ≤ k := by linarith
            have hnn : 0 ≤ 10 * (k : ℝ) * L₀ * T₀ ^ 2 := by positivity
            have h1 : 10 * (k : ℝ) * L₀ * T₀ ^ 2 ≤ 10 * (k : ℝ) ^ 2 * L₀ * T₀ ^ 2 := by
              have := mul_le_mul_of_nonneg_left hk1 hnn
              linarith [show 10 * (k : ℝ) * L₀ * T₀ ^ 2 * (k : ℝ) = 10 * (k : ℝ) ^ 2 * L₀ * T₀ ^ 2 by ring]
            linarith
          have h1 : 10 * (k : ℝ) * L₀ * T₀ ^ 2 * U ≤ U := by
            have := mul_le_mul_of_nonneg_right hL₀T₀_k hU_pos.le; linarith
          have h2 : (k : ℝ) * M * Q ≤ (k : ℝ) * M * U :=
            mul_le_mul_of_nonneg_left hU_geQ (by positivity)
          linarith
        have hsum_u :
            ∑ q : Fin k × Fin k, ∫ s in S'.t₀..S'.t₁, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖ ≤
            (k : ℝ) ^ 2 * (2 * K_A + (1 + (k : ℝ) * M)) * U := by
          calc ∑ q : Fin k × Fin k, ∫ s in S'.t₀..S'.t₁, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖
              ≤ ∑ _q : Fin k × Fin k, (2 * K_A + (1 + (k : ℝ) * M)) * U := by
                refine Finset.sum_le_sum fun q _ => ?_
                have := S'.uDiff_variation_bound q.1 q.2 intervalIntegrable_const hf_bound
                linarith
            _ = (k : ℝ) ^ 2 * (2 * K_A + (1 + (k : ℝ) * M)) * U := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                  nsmul_eq_mul]; push_cast; ring
        have hpot_b : ∫ s in S'.t₀..S'.t₁, |S'.potDeriv s| ≤ 2 * K_A * U ^ 2 := by
          have h1 := S'.potDeriv_integral_bound hv_le_2U
          have h2 : 2 * U * S'.A_val ≤ 2 * U * (K_A * U) :=
            mul_le_mul_of_nonneg_left hA_le (by positivity)
          linarith [show 2 * U * (K_A * U) = 2 * K_A * U ^ 2 by ring]
        unfold Ψ M_var
        have ht1 : (4 * (k : ℝ) / (lam * U)) *
              (∑ q : Fin k × Fin k, ∫ s in S'.t₀..S'.t₁, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖) ≤
            (k : ℝ) ^ 2 * (4 * (k : ℝ) / lam) * (2 * K_A + (1 + (k : ℝ) * M)) := by
          calc (4 * (k : ℝ) / (lam * U)) *
                (∑ q : Fin k × Fin k, ∫ s in S'.t₀..S'.t₁, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖)
              ≤ (4 * (k : ℝ) / (lam * U)) * ((k : ℝ) ^ 2 * (2 * K_A + (1 + (k : ℝ) * M)) * U) :=
                mul_le_mul_of_nonneg_left hsum_u (by positivity)
            _ = (k : ℝ) ^ 2 * (4 * (k : ℝ) / lam) * (2 * K_A + (1 + (k : ℝ) * M)) := by
                field_simp [ne_of_gt hlam_pos, ne_of_gt hU_pos]
        have ht2 : (2 / (lam * U ^ 2)) * (∫ s in S'.t₀..S'.t₁, |S'.potDeriv s|) ≤
            (2 / lam) * (2 * K_A) := by
          calc (2 / (lam * U ^ 2)) * (∫ s in S'.t₀..S'.t₁, |S'.potDeriv s|)
              ≤ (2 / (lam * U ^ 2)) * (2 * K_A * U ^ 2) :=
                mul_le_mul_of_nonneg_left hpot_b (by positivity)
            _ = (2 / lam) * (2 * K_A) := by
                field_simp [ne_of_gt hlam_pos, ne_of_gt hU_pos]
        linarith
      obtain ⟨sP, hsP0, hsPlast, hsP_mono, hsP_step⟩ :=
        exists_monotone_partition S'.ht hΨ_cont hΨ_mono hΨ0 hΨ1
      -- Helper: every `sP i ∈ S'.J`.
      have hsP_mem : ∀ r : Fin (n_pieces + 1), sP r ∈ S'.J := by
        intro r
        have hle_gen : ∀ m₁ m₂ : ℕ, (h1 : m₁ ≤ m₂) → (h2 : m₂ ≤ n_pieces) →
            sP ⟨m₁, by omega⟩ ≤ sP ⟨m₂, by omega⟩ := by
          intro m₁ m₂ h1 h2
          induction h1 with
          | refl => exact le_rfl
          | @step m h1 ih => exact (ih (by omega)).trans (hsP_mono ⟨m, by omega⟩)
        exact ⟨hsP0 ▸ hle_gen 0 r.1 (Nat.zero_le _) (Nat.le_of_lt_succ r.2),
          hsPlast ▸ hle_gen r.1 n_pieces (Nat.le_of_lt_succ r.2) le_rfl⟩
      -- Cover each piece `r : Fin n_pieces` by at most `C_piece` intervals of length `p / Q`.
      have hpiece_cov : ∀ r : Fin n_pieces,
          CoveredByIntervals (S'.visitSet p Q a₀ b₀ ∩ Icc (sP r.castSucc) (sP r.succ)) C_piece (p / Q) := by
        intro r
        let pa := sP r.castSucc
        let pb := sP r.succ
        have hpab : pa ≤ pb := hsP_mono r
        have hpa_mem : pa ∈ S'.J := hsP_mem r.castSucc
        have hpb_mem : pb ∈ S'.J := hsP_mem r.succ
        have hsub_p : Icc pa pb ⊆ S'.J := Icc_subset_Icc hpa_mem.1 hpb_mem.2
        -- If the piece doesn't meet `visitSet`, it's empty.
        by_cases hne : (S'.visitSet p Q a₀ b₀ ∩ Icc pa pb).Nonempty
        swap
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]
          exact (CoveredByIntervals.empty (p / Q)).mono_card (Nat.zero_le C_piece)
        rcases hne with ⟨t_v, ht_v_visit, ht_v_piece⟩
        -- Oscillation bounds on `[pa, pb]` from `Ψ pb - Ψ pa ≤ 1`.
        have hstep_r : Ψ pb - Ψ pa ≤ 1 := hsP_step r
        have hpot_osc : ∀ t ∈ Icc pa pb, |S'.N⁻¹ * S'.S_nu 1 t - S'.N⁻¹ * S'.S_nu 1 t_v| ≤ lam * U ^ 2 / 2 := by
          intro t ht
          have h1 : |S'.N⁻¹ * S'.S_nu 1 t - S'.N⁻¹ * S'.S_nu 1 t_v| ≤ ∫ s in pa..pb, |S'.potDeriv s| := by
            rcases le_total t_v t with hle | hle
            · rw [S'.pot_sub_eq_integral hle (hsub_p ht_v_piece) (hsub_p ht)]
              calc |∫ s in t_v..t, S'.potDeriv s|
                  ≤ ∫ s in t_v..t, |S'.potDeriv s| := intervalIntegral.abs_integral_le_integral_abs hle
                _ ≤ ∫ s in pa..pb, |S'.potDeriv s| := by
                    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hpab]
                    exact setIntegral_mono_set
                      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpab).mp
                        ((S'.potDeriv_continuousOn.mono hsub_p).abs.intervalIntegrable_of_Icc hpab))
                      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => abs_nonneg _)
                      (Filter.Eventually.of_forall (Ioc_subset_Ioc ht_v_piece.1 ht.2))
            · rw [abs_sub_comm, S'.pot_sub_eq_integral hle (hsub_p ht) (hsub_p ht_v_piece)]
              calc |∫ s in t..t_v, S'.potDeriv s|
                  ≤ ∫ s in t..t_v, |S'.potDeriv s| := intervalIntegral.abs_integral_le_integral_abs hle
                _ ≤ ∫ s in pa..pb, |S'.potDeriv s| := by
                    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hpab]
                    exact setIntegral_mono_set
                      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpab).mp
                        ((S'.potDeriv_continuousOn.mono hsub_p).abs.intervalIntegrable_of_Icc hpab))
                      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => abs_nonneg _)
                      (Filter.Eventually.of_forall (Ioc_subset_Ioc ht.1 ht_v_piece.2))
          have h2 : (2 / (lam * U ^ 2)) * (∫ s in pa..pb, |S'.potDeriv s|) ≤ Ψ pb - Ψ pa := by
            have hadd_pot : (∫ s in S'.t₀..pb, |S'.potDeriv s|) - (∫ s in S'.t₀..pa, |S'.potDeriv s|) =
                ∫ s in pa..pb, |S'.potDeriv s| := by
              have hpi : IntervalIntegrable (fun s => |S'.potDeriv s|) volume S'.t₀ S'.t₁ :=
                S'.potDeriv_continuousOn.abs.intervalIntegrable_of_Icc S'.ht
              have h := intervalIntegral.integral_add_adjacent_intervals
                (hpi.mono_set
                  (by rw [uIcc_of_le hpa_mem.1, uIcc_of_le S'.ht]; exact Icc_subset_Icc le_rfl hpa_mem.2))
                (hpi.mono_set
                  (by rw [uIcc_of_le hpab, uIcc_of_le S'.ht]; exact hsub_p))
              linarith
            have hu_diff_nn :
                0 ≤ (∑ q : Fin k × Fin k, ∫ s in S'.t₀..pb, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖) -
                    (∑ q : Fin k × Fin k, ∫ s in S'.t₀..pa, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_nonneg fun q _ => sub_nonneg.mpr ?_
              rw [intervalIntegral.integral_of_le hpa_mem.1, intervalIntegral.integral_of_le hpb_mem.1]
              exact setIntegral_mono_set
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpb_mem.1).mp
                  (((S'.uDeriv_intervalIntegrable q.1).sub (S'.uDeriv_intervalIntegrable q.2)).norm.mono_set
                    (by rw [uIcc_of_le hpb_mem.1, uIcc_of_le S'.ht]; exact Icc_subset_Icc le_rfl hpb_mem.2)))
                (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => norm_nonneg _)
                (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hpab))
            have hΨdiff : Ψ pb - Ψ pa =
                (4 * (k : ℝ) / (lam * U)) *
                  ((∑ q : Fin k × Fin k, ∫ s in S'.t₀..pb, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖) -
                   (∑ q : Fin k × Fin k, ∫ s in S'.t₀..pa, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖)) +
                (2 / (lam * U ^ 2)) * (∫ s in pa..pb, |S'.potDeriv s|) := by
              unfold Ψ; rw [← hadd_pot]; ring
            have hc1 : 0 ≤ 4 * (k : ℝ) / (lam * U) := by positivity
            rw [hΨdiff]
            exact le_add_of_nonneg_left (mul_nonneg hc1 hu_diff_nn)
          have h3 : ∫ s in pa..pb, |S'.potDeriv s| ≤ lam * U ^ 2 / 2 := by
            have hpos : 0 < 2 / (lam * U ^ 2) := by positivity
            have hle1 : (2 / (lam * U ^ 2)) * (∫ s in pa..pb, |S'.potDeriv s|) ≤ 1 := h2.trans hstep_r
            have hinv : (2 / (lam * U ^ 2))⁻¹ = lam * U ^ 2 / 2 := by
              field_simp [ne_of_gt hlam_pos, ne_of_gt hU_pos]
            have hle2 : ∫ s in pa..pb, |S'.potDeriv s| ≤ 1 / (2 / (lam * U ^ 2)) :=
              (le_div_iff₀' hpos).mpr hle1
            rwa [one_div, hinv] at hle2
          exact h1.trans h3
        have hu_osc : ∀ l₁ l₂ : Fin k, ∀ t ∈ Icc pa pb,
            ‖(S'.u l₁ t - S'.u l₂ t) - (S'.u l₁ t_v - S'.u l₂ t_v)‖ ≤ lam * U / (4 * (k : ℝ)) := by
          intro l₁ l₂ t ht
          have h1 : ‖(S'.u l₁ t - S'.u l₂ t) - (S'.u l₁ t_v - S'.u l₂ t_v)‖ ≤
              ∫ s in pa..pb, ‖S'.uDeriv l₁ s - S'.uDeriv l₂ s‖ := by
            rcases le_total t_v t with hle | hle
            · rw [S'.hu_sub_int l₁ l₂ hle (hsub_p ht_v_piece) (hsub_p ht)]
              calc ‖∫ s in t_v..t, (S'.uDeriv l₁ s - S'.uDeriv l₂ s)‖
                  ≤ ∫ s in t_v..t, ‖S'.uDeriv l₁ s - S'.uDeriv l₂ s‖ :=
                    intervalIntegral.norm_integral_le_integral_norm hle
                _ ≤ ∫ s in pa..pb, ‖S'.uDeriv l₁ s - S'.uDeriv l₂ s‖ := by
                    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hpab]
                    exact setIntegral_mono_set
                      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpab).mp
                        (((S'.uDeriv_intervalIntegrable l₁).sub (S'.uDeriv_intervalIntegrable l₂)).norm.mono_set
                          (by rw [uIcc_of_le hpab, uIcc_of_le S'.ht]; exact hsub_p)))
                      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => norm_nonneg _)
                      (Filter.Eventually.of_forall (Ioc_subset_Ioc ht_v_piece.1 ht.2))
            · have hrev : (S'.u l₁ t - S'.u l₂ t) - (S'.u l₁ t_v - S'.u l₂ t_v) =
                  -((S'.u l₁ t_v - S'.u l₂ t_v) - (S'.u l₁ t - S'.u l₂ t)) := by abel
              rw [hrev, norm_neg, S'.hu_sub_int l₁ l₂ hle (hsub_p ht) (hsub_p ht_v_piece)]
              calc ‖∫ s in t..t_v, (S'.uDeriv l₁ s - S'.uDeriv l₂ s)‖
                  ≤ ∫ s in t..t_v, ‖S'.uDeriv l₁ s - S'.uDeriv l₂ s‖ :=
                    intervalIntegral.norm_integral_le_integral_norm hle
                _ ≤ ∫ s in pa..pb, ‖S'.uDeriv l₁ s - S'.uDeriv l₂ s‖ := by
                    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hpab]
                    exact setIntegral_mono_set
                      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpab).mp
                        (((S'.uDeriv_intervalIntegrable l₁).sub (S'.uDeriv_intervalIntegrable l₂)).norm.mono_set
                          (by rw [uIcc_of_le hpab, uIcc_of_le S'.ht]; exact hsub_p)))
                      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => norm_nonneg _)
                      (Filter.Eventually.of_forall (Ioc_subset_Ioc ht.1 ht_v_piece.2))
          have h2 : (4 * (k : ℝ) / (lam * U)) * (∫ s in pa..pb, ‖S'.uDeriv l₁ s - S'.uDeriv l₂ s‖) ≤
              Ψ pb - Ψ pa := by
            have hadd_u : ∀ q : Fin k × Fin k,
                (∫ s in S'.t₀..pb, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖) -
                (∫ s in S'.t₀..pa, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖) =
                ∫ s in pa..pb, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖ := by
              intro q
              have h := intervalIntegral.integral_add_adjacent_intervals
                (((S'.uDeriv_intervalIntegrable q.1).sub (S'.uDeriv_intervalIntegrable q.2)).norm.mono_set
                  (by rw [uIcc_of_le hpa_mem.1, uIcc_of_le S'.ht]; exact Icc_subset_Icc le_rfl hpa_mem.2))
                (((S'.uDeriv_intervalIntegrable q.1).sub (S'.uDeriv_intervalIntegrable q.2)).norm.mono_set
                  (by rw [uIcc_of_le hpab, uIcc_of_le S'.ht]; exact hsub_p))
              linarith
            have hsingle : ∫ s in pa..pb, ‖S'.uDeriv l₁ s - S'.uDeriv l₂ s‖ ≤
                ∑ q : Fin k × Fin k, ∫ s in pa..pb, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖ :=
              single_le_sum_univ
                (fun q : Fin k × Fin k => ∫ s in pa..pb, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖)
                (fun _ => intervalIntegral.integral_nonneg hpab fun _ _ => norm_nonneg _)
                (l₁, l₂)
            have hpot_nn : 0 ≤ (∫ s in S'.t₀..pb, |S'.potDeriv s|) - (∫ s in S'.t₀..pa, |S'.potDeriv s|) := by
              rw [sub_nonneg, intervalIntegral.integral_of_le hpa_mem.1, intervalIntegral.integral_of_le hpb_mem.1]
              exact setIntegral_mono_set
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpb_mem.1).mp
                  ((S'.potDeriv_continuousOn.abs.intervalIntegrable_of_Icc S'.ht).mono_set
                    (by rw [uIcc_of_le hpb_mem.1, uIcc_of_le S'.ht]; exact Icc_subset_Icc le_rfl hpb_mem.2)))
                (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => abs_nonneg _)
                (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hpab))
            have hΨdiff : Ψ pb - Ψ pa =
                (4 * (k : ℝ) / (lam * U)) *
                  (∑ q : Fin k × Fin k, ∫ s in pa..pb, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖) +
                (2 / (lam * U ^ 2)) *
                  ((∫ s in S'.t₀..pb, |S'.potDeriv s|) - (∫ s in S'.t₀..pa, |S'.potDeriv s|)) := by
              unfold Ψ
              have hsub_sum :
                  (∑ q : Fin k × Fin k, ∫ s in S'.t₀..pb, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖) -
                  (∑ q : Fin k × Fin k, ∫ s in S'.t₀..pa, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖) =
                  ∑ q : Fin k × Fin k, ∫ s in pa..pb, ‖S'.uDeriv q.1 s - S'.uDeriv q.2 s‖ := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun q _ => hadd_u q
              rw [← hsub_sum]; ring
            have hc1 : 0 ≤ 4 * (k : ℝ) / (lam * U) := by positivity
            have hc2 : 0 ≤ 2 / (lam * U ^ 2) := by positivity
            rw [hΨdiff]
            exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hsingle hc1) (mul_nonneg hc2 hpot_nn)
          have h3 : ∫ s in pa..pb, ‖S'.uDeriv l₁ s - S'.uDeriv l₂ s‖ ≤ lam * U / (4 * (k : ℝ)) := by
            have hpos : 0 < 4 * (k : ℝ) / (lam * U) := by positivity
            have hle1 : (4 * (k : ℝ) / (lam * U)) * (∫ s in pa..pb, ‖S'.uDeriv l₁ s - S'.uDeriv l₂ s‖) ≤ 1 :=
              h2.trans hstep_r
            have hinv : (4 * (k : ℝ) / (lam * U))⁻¹ = lam * U / (4 * (k : ℝ)) := by
              field_simp [ne_of_gt hlam_pos, ne_of_gt hU_pos, ne_of_gt hk_pos]
            have hle2 : ∫ s in pa..pb, ‖S'.uDeriv l₁ s - S'.uDeriv l₂ s‖ ≤ 1 / (4 * (k : ℝ) / (lam * U)) :=
              (le_div_iff₀' hpos).mpr hle1
            rwa [one_div, hinv] at hle2
          exact h1.trans h3
        -- Dichotomy at `t_v`: Case 1 (`S_1 / N ≥ lam U²`) vs Case 2 (`S_1 / N < lam U²`).
        by_cases hcase1 : lam * U ^ 2 ≤ S'.N⁻¹ * S'.S_nu 1 t_v
        · -- Case 1: Potential energy is large on the entire piece, so `pb - pa ≤ K_case1 * (p / Q)`.
          have hS2_lb : ∀ t ∈ Icc pa pb, (lam ^ 2 / (4 * (k : ℝ) ^ 2)) * S'.N * U ^ 4 ≤
              S'.N⁻¹ * S'.S_nu 2 t := by
            intro t ht
            have hpot_t : lam * U ^ 2 / 2 ≤ S'.N⁻¹ * S'.S_nu 1 t := by
              linarith [neg_abs_le (S'.N⁻¹ * S'.S_nu 1 t - S'.N⁻¹ * S'.S_nu 1 t_v), hpot_osc t ht]
            have hcs := S'.S_nu_one_sq_le_S_nu_two t
            have hsq : (lam * U ^ 2 / 2) ^ 2 ≤ (S'.N⁻¹ * S'.S_nu 1 t) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hpot_t 2
            have hmul : (S'.N⁻¹ * S'.S_nu 1 t) ^ 2 ≤ S'.N⁻¹ * ((k : ℝ) ^ 2 * (S'.N⁻¹ * S'.S_nu 2 t)) := by
              have : (S'.N⁻¹ * S'.S_nu 1 t) ^ 2 = (S'.N⁻¹) ^ 2 * (S'.S_nu 1 t) ^ 2 := mul_pow _ _ 2
              rw [this]
              have hstep : (S'.N⁻¹) ^ 2 * (S'.S_nu 1 t) ^ 2 ≤ (S'.N⁻¹) ^ 2 * ((k : ℝ) ^ 2 * S'.S_nu 2 t) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
              linarith [show (S'.N⁻¹) ^ 2 * ((k : ℝ) ^ 2 * S'.S_nu 2 t) =
                S'.N⁻¹ * ((k : ℝ) ^ 2 * (S'.N⁻¹ * S'.S_nu 2 t)) by ring]
            have hN_pos := S'.hN
            have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
            have hfinal : (lam ^ 2 / (4 * (k : ℝ) ^ 2)) * S'.N * U ^ 4 * (S'.N⁻¹ * (k : ℝ) ^ 2) =
                (lam * U ^ 2 / 2) ^ 2 := by
              field_simp [ne_of_gt hN_pos, ne_of_gt hk2_pos]
              ring
            have hmul2 : (lam * U ^ 2 / 2) ^ 2 ≤ (S'.N⁻¹ * (k : ℝ) ^ 2) * (S'.N⁻¹ * S'.S_nu 2 t) := by
              linarith
            rw [← hfinal] at hmul2
            exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < S'.N⁻¹ * (k : ℝ) ^ 2)
          have hint_lb : (pb - pa) * ((lam ^ 2 / (4 * (k : ℝ) ^ 2)) * S'.N * U ^ 4) ≤ S'.A_val := by
            have h1 : ∫ _t in pa..pb, ((lam ^ 2 / (4 * (k : ℝ) ^ 2)) * S'.N * U ^ 4) ≤
                ∫ t in pa..pb, (S'.N⁻¹ * S'.S_nu 2 t) :=
              intervalIntegral.integral_mono_on hpab intervalIntegrable_const
                (((S'.S_nu_intervalIntegrable 2).mono_set
                  (by rw [uIcc_of_le hpab, uIcc_of_le S'.ht]; exact hsub_p)).const_mul S'.N⁻¹)
                hS2_lb
            simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
            have h2 : ∫ t in pa..pb, (S'.N⁻¹ * S'.S_nu 2 t) ≤ S'.A_val := by
              unfold GroupSystem.A_val
              rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hpab,
                intervalIntegral.integral_of_le S'.ht]
              exact setIntegral_mono_set
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le S'.ht).mp
                  ((S'.S_nu_intervalIntegrable 2).const_mul S'.N⁻¹))
                (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ =>
                  mul_nonneg (inv_nonneg.mpr S'.hN.le) (S'.S_nu_nonneg 2 t))
                (Filter.Eventually.of_forall (Ioc_subset_Ioc hpa_mem.1 hpb_mem.2))
            exact h1.trans h2
          have hpb_pa : pb - pa ≤ K_case1 * (p / Q) := by
            have hSN_pos := S'.hN
            have hcoef_pos : 0 < (lam ^ 2 / (4 * (k : ℝ) ^ 2)) * S'.N * U ^ 4 := by positivity
            have h1 : pb - pa ≤ K_A * U / ((lam ^ 2 / (4 * (k : ℝ) ^ 2)) * S'.N * U ^ 4) := by
              rw [le_div_iff₀ hcoef_pos]
              exact hint_lb.trans hA_le
            have h2 : K_A * U / ((lam ^ 2 / (4 * (k : ℝ) ^ 2)) * S'.N * U ^ 4) =
                (4 * (k : ℝ) ^ 2 * K_A / lam ^ 2) * (S'.N * U ^ 3)⁻¹ := by
              field_simp [ne_of_gt hlam_pos, ne_of_gt hk_pos, ne_of_gt S'.hN, ne_of_gt hU_pos]
            have h3 : (S'.N * U ^ 3)⁻¹ ≤ (p / Q) / a := by
              have hU3 : S'.N * Q ^ 3 ≤ S'.N * U ^ 3 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ.le hU_geQ 3) S'.hN.le
              have h4 : (S'.N * U ^ 3)⁻¹ ≤ (S'.N * Q ^ 3)⁻¹ :=
                inv_anti₀ (mul_pos S'.hN (pow_pos hQ 3)) hU3
              have h5 : (S'.N * Q ^ 3)⁻¹ ≤ (p / Q) / a := by
                rw [le_div_iff₀ ha, le_div_iff₀ hQ]
                have hp' : a / (S'.N * Q ^ 2) ≤ p := hSN ▸ hp
                rw [div_le_iff₀ (mul_pos S'.hN (sq_pos_of_pos hQ))] at hp'
                have hcalc : (S'.N * Q ^ 3)⁻¹ * a * Q * (S'.N * Q ^ 2) = a := by
                  field_simp [ne_of_gt S'.hN, ne_of_gt hQ]
                have h6 : (S'.N * Q ^ 3)⁻¹ * a * Q * (S'.N * Q ^ 2) ≤ p * (S'.N * Q ^ 2) := by
                  rw [hcalc]; exact hp'
                exact le_of_mul_le_mul_right h6 (mul_pos S'.hN (sq_pos_of_pos hQ))
              exact h4.trans h5
            have h4 : (4 * (k : ℝ) ^ 2 * K_A / lam ^ 2) * ((p / Q) / a) = K_case1 * (p / Q) := by
              unfold K_case1; ring
            have hnn : 0 ≤ 4 * (k : ℝ) ^ 2 * K_A / lam ^ 2 := by positivity
            calc pb - pa ≤ (4 * (k : ℝ) ^ 2 * K_A / lam ^ 2) * (S'.N * U ^ 3)⁻¹ := h2 ▸ h1
              _ ≤ (4 * (k : ℝ) ^ 2 * K_A / lam ^ 2) * ((p / Q) / a) := mul_le_mul_of_nonneg_left h3 hnn
              _ = K_case1 * (p / Q) := h4
          have hcov := CoveredByIntervals.Icc_of_le_mul hpab hlen_pos hpb_pa
          exact (hcov.mono_set Set.inter_subset_right).mono_card (le_max_left _ _)
        · -- Case 2: Potential energy is `< lam U²` at `t_v`, so kinetic energy exceeds `(1/2) k lam² U²`.
          push Not at hcase1
          have hkin_big : (k : ℝ) * (lam * U) ^ 2 < ∑ l : Fin k, ‖S'.u l t_v - S'.uMean t_v‖ ^ 2 := by
            have hH_tv := hH_visit t_v ht_v_visit
            unfold GroupSystem.H_val at hH_tv
            have h1 : (lam + (k : ℝ) * lam ^ 2 / 2) * U ^ 2 < c_E * U ^ 2 :=
              mul_lt_mul_of_pos_right hlam_sum (sq_pos_of_pos hU_pos)
            linarith [show (k : ℝ) * (lam * U) ^ 2 = 2 * ((k : ℝ) * lam ^ 2 / 2 * U ^ 2) by ring]
          -- Pigeonhole: some `l₀` has `‖u l₀ t_v - ū t_v‖ > lam U`, hence some `j₀` has `‖u l₀ - u j₀‖ ≥ lam U`.
          have hex_u : ∃ l₀ j₀ : Fin k, lam * U ≤ ‖S'.u j₀ t_v - S'.u l₀ t_v‖ := by
            have hex_mean : ∃ l₀ : Fin k, (lam * U) ^ 2 < ‖S'.u l₀ t_v - S'.uMean t_v‖ ^ 2 := by
              by_contra hall
              push Not at hall
              have hsum_le : ∑ l : Fin k, ‖S'.u l t_v - S'.uMean t_v‖ ^ 2 ≤ (k : ℝ) * (lam * U) ^ 2 := by
                calc ∑ l : Fin k, ‖S'.u l t_v - S'.uMean t_v‖ ^ 2
                    ≤ ∑ _l : Fin k, (lam * U) ^ 2 := Finset.sum_le_sum fun l _ => hall l
                  _ = (k : ℝ) * (lam * U) ^ 2 := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              linarith
            rcases hex_mean with ⟨l₀, hl₀⟩
            have hl₀_norm : lam * U < ‖S'.u l₀ t_v - S'.uMean t_v‖ := by
              by_contra hle; push Not at hle
              have := pow_le_pow_left₀ (norm_nonneg _) hle 2
              linarith
            by_contra hall
            push Not at hall
            have heq : S'.u l₀ t_v - S'.uMean t_v = (k : ℝ)⁻¹ • ∑ j : Fin k, (S'.u l₀ t_v - S'.u j t_v) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul]
              rfl
            have hbound : ‖S'.u l₀ t_v - S'.uMean t_v‖ < lam * U := by
              rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
              have hsum_lt : ‖∑ j : Fin k, (S'.u l₀ t_v - S'.u j t_v)‖ < (k : ℝ) * (lam * U) := by
                calc ‖∑ j : Fin k, (S'.u l₀ t_v - S'.u j t_v)‖
                    ≤ ∑ j : Fin k, ‖S'.u l₀ t_v - S'.u j t_v‖ := norm_sum_le _ _
                  _ < ∑ _j : Fin k, (lam * U) := by
                      refine Finset.sum_lt_sum_of_nonempty ⟨l₀, Finset.mem_univ _⟩ fun j _ => ?_
                      rw [norm_sub_rev]; exact hall l₀ j
                  _ = (k : ℝ) * (lam * U) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hk_pos)
              rwa [inv_mul_cancel_left₀ (ne_of_gt hk_pos)] at this
            linarith
          obtain ⟨e, S₁, S₂, he_norm, hS₁, hS₂, hdisj, huniv, hgap_u⟩ :=
            exists_gap_partition hk2 (fun l => S'.u l t_v) (mul_pos hlam_pos hU_pos) hex_u
          -- For every cross pair `(l₁, l₂) ∈ S₁ × S₂`, `z'(t) ≥ lam * U / (2 * k)` on `[pa, pb]`.
          let c_vel : ℝ := lam * U / (2 * (k : ℝ))
          have hc_vel_pos : 0 < c_vel := by positivity
          let crossPairs : Finset (Fin k × Fin k) := S₁ ×ˢ S₂
          let m_cross : ℕ := crossPairs.card
          have hm_cross_le : m_cross ≤ k * k := by
            have h1 : crossPairs.card ≤ Fintype.card (Fin k × Fin k) := Finset.card_le_univ _
            simpa using h1
          let eCross : Fin m_cross ≃ {q // q ∈ crossPairs} := crossPairs.equivFin.symm
          -- Apply `crossing_interval_and_impulse` to each cross pair.
          have hcross_iv : ∀ idx : Fin m_cross,
              let l₁ := (eCross idx).1.1
              let l₂ := (eCross idx).1.2
              let z : ℝ → ℝ := fun t => inner ℝ (S'.x l₂ t - S'.x l₁ t) e
              ∃ α β : ℝ,
                pa ≤ α ∧ α ≤ β ∧ β ≤ pb ∧ β - α ≤ 4 * p / c_vel ∧
                (∀ t ∈ Icc pa pb, |z t| ≤ 2 * p → t ∈ Icc α β) ∧
                (∀ s₁ s₂ : ℝ, s₁ < s₂ → Icc s₁ s₂ ⊆ Icc pa pb → Disjoint (Ioo s₁ s₂) (Ioo α β) →
                  (∀ t ∈ Icc s₁ s₂, 2 * p ≤ |z t|) ∧
                  ∫ t in s₁..s₂, (z t ^ 2)⁻¹ ≤ (2 * c_vel * p)⁻¹) := by
            intro idx
            let l₁ := (eCross idx).1.1
            let l₂ := (eCross idx).1.2
            have hl₁ : l₁ ∈ S₁ := (Finset.mem_product.mp (eCross idx).2).1
            have hl₂ : l₂ ∈ S₂ := (Finset.mem_product.mp (eCross idx).2).2
            let z : ℝ → ℝ := fun t => inner ℝ (S'.x l₂ t - S'.x l₁ t) e
            let z' : ℝ → ℝ := fun t => inner ℝ (S'.v l₂ t - S'.v l₁ t) e
            refine crossing_interval_and_impulse (z := z) (z' := z') hpab hc_vel_pos hp_pos
              ((((S'.hx_cont l₂).sub (S'.hx_cont l₁)).mono hsub_p).inner continuousOn_const)
              ((((S'.hv_cont l₂).sub (S'.hv_cont l₁)).mono hsub_p).inner continuousOn_const)
              (fun s hs t ht => by
                let projE : R3 →L[ℝ] ℝ := innerSL ℝ e
                have h1 : S'.x l₂ t - S'.x l₁ t - (S'.x l₂ s - S'.x l₁ s) =
                    ∫ τ in s..t, (S'.v l₂ τ - S'.v l₁ τ) := by
                  rcases le_total s t with hst | hts
                  · exact S'.hx_sub_int l₂ l₁ hst (hsub_p hs) (hsub_p ht)
                  · have hrev := S'.hx_sub_int l₂ l₁ hts (hsub_p ht) (hsub_p hs)
                    rw [intervalIntegral.integral_symm t s, ← hrev]
                    abel
                have hint_v : IntervalIntegrable (fun τ => S'.v l₂ τ - S'.v l₁ τ) volume s t := by
                  apply ContinuousOn.intervalIntegrable
                  exact ((S'.hv_cont l₂).sub (S'.hv_cont l₁)).mono
                    (uIcc_subset_Icc (hsub_p hs) (hsub_p ht))
                have h2 := congrArg projE h1
                rw [map_sub, ← projE.intervalIntegral_comp_comm hint_v] at h2
                simpa [z, z', projE, real_inner_comm e] using h2)
              (fun t ht => by
                have hgap_l : lam * U / (k : ℝ) ≤ inner ℝ (S'.u l₂ t_v - S'.u l₁ t_v) e := by
                  have h1 := hgap_u l₁ hl₁ l₂ hl₂
                  have h2 : lam * U / (k : ℝ) ≤ lam * U / ((k : ℝ) - 1) :=
                    div_le_div_of_nonneg_left (mul_pos hlam_pos hU_pos).le
                      (by linarith : (0 : ℝ) < (k : ℝ) - 1) (by linarith)
                  exact h2.trans h1
                have hosc_l : |inner ℝ ((S'.u l₂ t - S'.u l₁ t) - (S'.u l₂ t_v - S'.u l₁ t_v)) e| ≤
                    lam * U / (4 * (k : ℝ)) := by
                  calc |inner ℝ ((S'.u l₂ t - S'.u l₁ t) - (S'.u l₂ t_v - S'.u l₁ t_v)) e|
                      ≤ ‖(S'.u l₂ t - S'.u l₁ t) - (S'.u l₂ t_v - S'.u l₁ t_v)‖ * ‖e‖ :=
                        abs_real_inner_le_norm _ _
                    _ = ‖(S'.u l₂ t - S'.u l₁ t) - (S'.u l₂ t_v - S'.u l₁ t_v)‖ := by rw [he_norm, mul_one]
                    _ ≤ lam * U / (4 * (k : ℝ)) := hu_osc l₂ l₁ t ht
                have hg_l : |inner ℝ (S'.g l₂ t - S'.g l₁ t) e| ≤ lam * U / (4 * (k : ℝ)) := by
                  calc |inner ℝ (S'.g l₂ t - S'.g l₁ t) e|
                      ≤ ‖S'.g l₂ t - S'.g l₁ t‖ * ‖e‖ := abs_real_inner_le_norm _ _
                    _ = ‖S'.g l₂ t - S'.g l₁ t‖ := by rw [he_norm, mul_one]
                    _ ≤ ‖S'.g l₂ t‖ + ‖S'.g l₁ t‖ := norm_sub_le _ _
                    _ ≤ g_b + g_b := add_le_add (hg' l₂ t (hsub_p ht)) (hg' l₁ t (hsub_p ht))
                    _ ≤ lam * Q / (4 * (k : ℝ)) := by linarith [hsmall.2.1]
                    _ ≤ lam * U / (4 * (k : ℝ)) := by
                        apply div_le_div_of_nonneg_right _ (by positivity)
                        exact mul_le_mul_of_nonneg_left hU_geQ hlam_pos.le
                have hdecomp : z' t =
                    inner ℝ (S'.u l₂ t_v - S'.u l₁ t_v) e +
                    inner ℝ ((S'.u l₂ t - S'.u l₁ t) - (S'.u l₂ t_v - S'.u l₁ t_v)) e +
                    inner ℝ (S'.g l₂ t - S'.g l₁ t) e := by
                  unfold z'
                  rw [S'.hv_eq l₂ t (hsub_p ht), S'.hv_eq l₁ t (hsub_p ht)]
                  have : (S'.u l₂ t + S'.g l₂ t) - (S'.u l₁ t + S'.g l₁ t) =
                      (S'.u l₂ t_v - S'.u l₁ t_v) +
                      ((S'.u l₂ t - S'.u l₁ t) - (S'.u l₂ t_v - S'.u l₁ t_v)) +
                      (S'.g l₂ t - S'.g l₁ t) := by abel
                  rw [this, inner_add_left, inner_add_left]
                rw [hdecomp]
                unfold c_vel
                have hfrac : lam * U / (2 * (k : ℝ)) =
                    lam * U / (k : ℝ) - lam * U / (4 * (k : ℝ)) - lam * U / (4 * (k : ℝ)) := by ring
                linarith [neg_abs_le (inner ℝ ((S'.u l₂ t - S'.u l₁ t) - (S'.u l₂ t_v - S'.u l₁ t_v)) e),
                  neg_abs_le (inner ℝ (S'.g l₂ t - S'.g l₁ t) e)])
          choose α β hα_ge hαβ hβ_le hαβ_len _ hdisj_imp using hcross_iv
          -- Sort all endpoints `{pa, pb} ∪ {α idx, β idx}` into `L ≤ 2 * m_cross + 1` subintervals.
          obtain ⟨L, sC, hL_ge1, hL_le, hsC0, hsClast, hsC_mono, hsC_dich⟩ :=
            interval_complement_partition hpab α β hα_ge hαβ hβ_le
          have hsC_mem : ∀ q : Fin (L + 1), sC q ∈ Icc pa pb := by
            intro q
            have hle_gen : ∀ m₁ m₂ : ℕ, (h1 : m₁ ≤ m₂) → (h2 : m₂ ≤ L) →
                sC ⟨m₁, by omega⟩ ≤ sC ⟨m₂, by omega⟩ := by
              intro m₁ m₂ h1 h2
              induction h1 with
              | refl => exact le_rfl
              | @step m h1 ih => exact (ih (by omega)).trans (hsC_mono ⟨m, by omega⟩)
            exact ⟨hsC0 ▸ hle_gen 0 q.1 (Nat.zero_le _) (Nat.le_of_lt_succ q.2),
              hsClast ▸ hle_gen q.1 L (Nat.le_of_lt_succ q.2) le_rfl⟩
          -- Cover each elementary subinterval `[sC q.castSucc, sC q.succ]`.
          let C_elem : ℕ := max (max 1 C_cross) (C_sub M_case2)
          have helem_cov : ∀ q : Fin L,
              CoveredByIntervals
                ((S'.visitSet p Q a₀ b₀ ∩ Icc pa pb) ∩ Icc (sC q.castSucc) (sC q.succ))
                C_elem (p / Q) := by
            intro q
            let s₁ := sC q.castSucc
            let s₂ := sC q.succ
            have hs12 : s₁ ≤ s₂ := hsC_mono q
            rcases eq_or_lt_of_le hs12 with heq | hlt
            · -- Singleton subinterval `s₁ = s₂`: covered by 1 interval `[s₁, s₁]`.
              have hcov1 : CoveredByIntervals (Icc s₁ s₂) 1 (p / Q) := by
                refine ⟨1, fun _ => (s₁, s₂), le_rfl, fun _ => ⟨hs12, by rw [heq, sub_self]; exact hlen_pos.le⟩,
                  fun t ht => mem_iUnion.mpr ⟨0, ht⟩⟩
              exact (hcov1.mono_set Set.inter_subset_right).mono_card
                ((le_max_left _ _).trans (le_max_left _ _))
            · rcases hsC_dich q hlt with ⟨idx, hsub_iv⟩ | hall_disj
              · -- Contained in `[α idx, β idx]` of length `≤ 4 p / c_vel ≤ K_cross * (p / Q)`.
                have hlen_iv : β idx - α idx ≤ K_cross * (p / Q) := by
                  have h1 := hαβ_len idx
                  have h2 : 4 * p / c_vel = (8 * (k : ℝ) / lam) * (p / U) := by
                    unfold c_vel; field_simp [ne_of_gt hlam_pos, ne_of_gt hU_pos, ne_of_gt hk_pos]
                    ring
                  have h3 : p / U ≤ p / Q := div_le_div_of_nonneg_left hp_pos.le hQ hU_geQ
                  have hnn : 0 ≤ 8 * (k : ℝ) / lam := by positivity
                  calc β idx - α idx ≤ (8 * (k : ℝ) / lam) * (p / U) := h2 ▸ h1
                    _ ≤ K_cross * (p / Q) := mul_le_mul_of_nonneg_left h3 hnn
                have hcov_iv := CoveredByIntervals.Icc_of_le_mul (hαβ idx) hlen_pos hlen_iv
                exact (hcov_iv.mono_set (Set.inter_subset_right.trans hsub_iv)).mono_card
                  ((le_max_right _ _).trans (le_max_left _ _))
              · -- Disjoint from all `(α idx, β idx)`: apply the Step 1 splitting rule on `[s₁, s₂]`!
                have hs12_sub : Icc s₁ s₂ ⊆ Icc pa pb :=
                  Icc_subset_Icc (hsC_mem q.castSucc).1 (hsC_mem q.succ).2
                let S_elem := S'.restrict s₁ s₂ hs12 (hsub_p (hsC_mem q.castSucc)) (hsub_p (hsC_mem q.succ))
                have hcov_split := splitting_rule S_elem hQ (by positivity : (0 : ℝ) ≤ (k : ℝ) / (lam * a))
                  (fun l => restrict_B_le S' hs12 (hsub_p (hsC_mem q.castSucc)) (hsub_p (hsC_mem q.succ)) hB' l)
                  hS₁ hS₂ hdisj huniv
                  (fun l₁ hl₁ l₂ hl₂ t ht => by
                    let idx : Fin m_cross := eCross.symm ⟨(l₁, l₂), Finset.mem_product.mpr ⟨hl₁, hl₂⟩⟩
                    have hidx_eq : (eCross idx).1 = (l₁, l₂) := by simp [idx]
                    have hge2p := (hdisj_imp idx s₁ s₂ hlt hs12_sub (hall_disj idx)).1 t ht
                    have hproj_le : |inner ℝ (S'.x l₂ t - S'.x l₁ t) e| ≤ ‖S'.x l₂ t - S'.x l₁ t‖ := by
                      have := abs_real_inner_le_norm (S'.x l₂ t - S'.x l₁ t) e
                      rwa [he_norm, mul_one] at this
                    have h2p : 2 * p ≤ |inner ℝ (S'.x l₂ t - S'.x l₁ t) e| := by
                      simpa [hidx_eq] using hge2p
                    change p < ‖S'.x l₁ t - S'.x l₂ t‖
                    rw [norm_sub_rev]
                    linarith)
                  (fun l₁ hl₁ l₂ hl₂ hsim => by
                    let idx : Fin m_cross := eCross.symm ⟨(l₁, l₂), Finset.mem_product.mpr ⟨hl₁, hl₂⟩⟩
                    have hidx_eq : (eCross idx).1 = (l₁, l₂) := by simp [idx]
                    have hge2p := (hdisj_imp idx s₁ s₂ hlt hs12_sub (hall_disj idx)).1
                    have himp := (hdisj_imp idx s₁ s₂ hlt hs12_sub (hall_disj idx)).2
                    have himp' : ∫ t in s₁..s₂, ((inner ℝ (S'.x l₂ t - S'.x l₁ t) e) ^ 2)⁻¹ ≤
                        (2 * c_vel * p)⁻¹ := by simpa [hidx_eq] using himp
                    have hint_r : IntervalIntegrable (fun t => (S_elem.r l₁ l₂ t ^ 2)⁻¹) volume s₁ s₂ := by
                      refine ContinuousOn.intervalIntegrable_of_Icc hs12 ?_
                      exact (((S_elem.hx_cont l₁).sub (S_elem.hx_cont l₂)).norm.pow 2).inv₀ fun t ht =>
                        pow_ne_zero 2 (ne_of_gt (S_elem.hsep l₁ l₂ hsim.1 hsim.2 t ht))
                    have hint_z : IntervalIntegrable
                        (fun t => ((inner ℝ (S'.x l₂ t - S'.x l₁ t) e) ^ 2)⁻¹) volume s₁ s₂ := by
                      refine ContinuousOn.intervalIntegrable_of_Icc hs12 ?_
                      have hz_cont : ContinuousOn (fun t => inner ℝ (S'.x l₂ t - S'.x l₁ t) e) (Icc s₁ s₂) :=
                        (((S'.hx_cont l₂).sub (S'.hx_cont l₁)).mono (hs12_sub.trans hsub_p)).inner continuousOn_const
                      exact (hz_cont.pow 2).inv₀ fun t ht => by
                        have h2p : 2 * p ≤ |inner ℝ (S'.x l₂ t - S'.x l₁ t) e| := by
                          simpa [hidx_eq] using hge2p t ht
                        have hne : inner ℝ (S'.x l₂ t - S'.x l₁ t) e ≠ 0 := fun h0 => by
                          rw [h0, abs_zero] at h2p; linarith
                        exact pow_ne_zero 2 hne
                    have hmono_rz : ∫ t in s₁..s₂, (S_elem.r l₁ l₂ t ^ 2)⁻¹ ≤
                        ∫ t in s₁..s₂, ((inner ℝ (S'.x l₂ t - S'.x l₁ t) e) ^ 2)⁻¹ := by
                      refine intervalIntegral.integral_mono_on hs12 hint_r hint_z fun t ht => ?_
                      have h2p : 2 * p ≤ |inner ℝ (S'.x l₂ t - S'.x l₁ t) e| := by
                        simpa [hidx_eq] using hge2p t ht
                      have hz_pos : 0 < (inner ℝ (S'.x l₂ t - S'.x l₁ t) e) ^ 2 := by
                        have hne : inner ℝ (S'.x l₂ t - S'.x l₁ t) e ≠ 0 := fun h0 => by
                          rw [h0, abs_zero] at h2p; linarith
                        exact sq_pos_of_ne_zero hne
                      have hproj : |inner ℝ (S'.x l₂ t - S'.x l₁ t) e| ≤ ‖S'.x l₁ t - S'.x l₂ t‖ := by
                        rw [norm_sub_rev]
                        have := abs_real_inner_le_norm (S'.x l₂ t - S'.x l₁ t) e
                        rwa [he_norm, mul_one] at this
                      have hsq_le : (inner ℝ (S'.x l₂ t - S'.x l₁ t) e) ^ 2 ≤ S_elem.r l₁ l₂ t ^ 2 := by
                        rw [← sq_abs]
                        exact pow_le_pow_left₀ (abs_nonneg _) hproj 2
                      exact inv_anti₀ hz_pos hsq_le
                    have hbound : S'.N⁻¹ * (2 * c_vel * p)⁻¹ ≤ ((k : ℝ) / (lam * a)) * Q := by
                      have hSN_pos := S'.hN
                      have h1 : S'.N⁻¹ * (2 * c_vel * p)⁻¹ = (k : ℝ) / (lam * S'.N * U * p) := by
                        unfold c_vel
                        field_simp [ne_of_gt hSN_pos, ne_of_gt hlam_pos, ne_of_gt hU_pos, ne_of_gt hk_pos, ne_of_gt hp_pos]
                      rw [h1]
                      have hp' : a ≤ S'.N * Q ^ 2 * p := by
                        have h := (div_le_iff₀ (mul_pos hSN_pos (sq_pos_of_pos hQ))).mp (hSN ▸ hp)
                        linarith
                      have h2 : a ≤ S'.N * Q * U * p := by
                        have h3 : S'.N * Q ^ 2 * p ≤ S'.N * Q * U * p := by
                          have h4 := mul_le_mul_of_nonneg_left hU_geQ (mul_pos (mul_pos hSN_pos hQ) hp_pos).le
                          linarith [show S'.N * Q * p * Q = S'.N * Q ^ 2 * p by ring,
                            show S'.N * Q * p * U = S'.N * Q * U * p by ring]
                        exact hp'.trans h3
                      rw [div_le_iff₀ (by positivity)]
                      have hcalc : (k : ℝ) / (lam * a) * Q * (lam * S'.N * U * p) =
                          (k : ℝ) * (S'.N * Q * U * p) / a := by
                        field_simp [ne_of_gt hlam_pos, ne_of_gt ha]
                      rw [hcalc, le_div_iff₀ ha]
                      exact mul_le_mul_of_nonneg_left h2 hk_pos.le
                    exact ((mul_le_mul_of_nonneg_left (hmono_rz.trans himp')
                      (inv_nonneg.mpr S'.hN.le)).trans hbound))
                  (fun m hm S'' ht₀'' ht₁'' hN'' hL₀'' hg'' hB'' =>
                    hC_sub_works M_case2 hM_case2_nn m hm S'' p Q (hL₀''.trans hSL₀') hQ
                      (by rw [show S''.N = S'.N from hN'', hSN]; exact hp)
                      (fun l t ht => by
                        rcases hg'' l with ⟨l₀, hl₀⟩
                        rw [hl₀ t ht, hN'']
                        have ht' : t ∈ Icc s₁ s₂ := by
                          change t ∈ Icc S''.t₀ S''.t₁ at ht
                          rwa [show S''.t₀ = s₁ from ht₀'', show S''.t₁ = s₂ from ht₁''] at ht
                        exact hg' l₀ t (hs12_sub.trans hsub_p ht'))
                      hB''
                      (by
                        rw [ht₀'', ht₁'', hN'']
                        exact hreg_sub s₁ s₂ hs12 (hsub_p (hsC_mem q.castSucc)) (hsub_p (hsC_mem q.succ))))
                  a₀ b₀ hab₀
                have hsub_vis :
                    (S'.visitSet p Q a₀ b₀ ∩ Icc pa pb) ∩ Icc s₁ s₂ ⊆ S_elem.visitSet p Q a₀ b₀ := by
                  intro t ⟨⟨htv, _⟩, ht12⟩
                  exact ⟨ht12, htv.2⟩
                exact (hcov_split.mono_set hsub_vis).mono_card (le_max_right _ _)
          have hcov_p := covered_of_partition hL_ge1 hsC0 hsClast hsC_mono
            Set.inter_subset_right helem_cov
          have hL_card : L * C_elem ≤ (2 * (k * k) + 1) * C_elem :=
            Nat.mul_le_mul_right C_elem (by omega)
          exact hcov_p.mono_card (hL_card.trans (le_max_right _ _))
      have hcov_S' := covered_of_partition (Nat.succ_pos _) hsP0 hsPlast hsP_mono
        (Set.sep_subset S'.J _) hpiece_cov
      exact hcov_S'.mono_card ((le_max_right _ _).trans (le_max_right _ _))
    -- Finally, either `L₀ = G = 0` (apply `hcore` directly without time subdivision),
    -- or subdivide `S.J` into `n_time` subintervals of length `≤ T₀` and apply `hcore` to each.
    rcases hreg with h0 | ⟨hlen1, hQa⟩
    · have hcov := hcore S rfl hSL₀ hg hB (Or.inl h0) i j hij
      have hnt_pos : 1 ≤ n_time := Nat.succ_pos _
      exact hcov.mono_card (by nlinarith)
    · let step : ℝ := (S.t₁ - S.t₀) / n_time
      have hnt_pos : (0 : ℝ) < n_time := by positivity
      have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr S.ht) hnt_pos.le
      have hstep_le : step ≤ T₀ := by
        rw [div_le_iff₀ hnt_pos]
        have h1 : 1 / T₀ ≤ (n_time : ℝ) := by
          have := Nat.le_ceil (max (1 / T₀) 0)
          have h2 : 1 / T₀ ≤ max (1 / T₀) 0 := le_max_left _ _
          have h3 : (Nat.ceil (max (1 / T₀) 0) : ℝ) ≤ n_time := by exact_mod_cast Nat.le_succ _
          linarith
        have h2 : (1 : ℝ) ≤ T₀ * n_time := by
          have := (div_le_iff₀ hT₀_pos).mp h1
          linarith
        linarith
      let sT : Fin (n_time + 1) → ℝ := fun r => S.t₀ + r.1 * step
      have hsT0 : sT 0 = S.t₀ := by simp [sT]
      have hsTlast : sT (Fin.last n_time) = S.t₁ := by
        simp only [sT, Fin.val_last, step]
        rw [mul_div_cancel₀ _ (ne_of_gt hnt_pos)]
        ring
      have hsT_mono : ∀ r : Fin n_time, sT r.castSucc ≤ sT r.succ := by
        intro r; simp only [sT, Fin.val_castSucc, Fin.val_succ]; push_cast; nlinarith
      have hsT_mem : ∀ r : Fin (n_time + 1), sT r ∈ S.J := by
        intro r
        refine ⟨by simp only [sT]; nlinarith [Nat.cast_nonneg (α := ℝ) r.1], ?_⟩
        simp only [sT]
        have hr : (r.1 : ℝ) ≤ n_time := by exact_mod_cast Nat.le_of_lt_succ r.2
        have hprod : (n_time : ℝ) * step = S.t₁ - S.t₀ := mul_div_cancel₀ _ (ne_of_gt hnt_pos)
        nlinarith
      refine covered_of_partition (Nat.succ_pos _) hsT0 hsTlast hsT_mono (Set.sep_subset S.J _) fun r => ?_
      let S_r := S.restrict (sT r.castSucc) (sT r.succ) (hsT_mono r)
        (hsT_mem r.castSucc) (hsT_mem r.succ)
      have hlen_r : S_r.t₁ - S_r.t₀ ≤ T₀ := by
        change sT r.succ - sT r.castSucc ≤ T₀
        simp only [sT, Fin.val_succ, Fin.val_castSucc]
        push_cast; linarith
      have hcov_r := hcore S_r rfl hSL₀
        (fun l t ht => hg l t (Icc_subset_Icc (hsT_mem r.castSucc).1 (hsT_mem r.succ).2 ht))
        (fun l => restrict_B_le S (hsT_mono r) (hsT_mem r.castSucc) (hsT_mem r.succ) hB l)
        (Or.inr ⟨hlen_r, hQa⟩) i j hij
      have hsub_r : S.visitSet p Q i j ∩ Icc (sT r.castSucc) (sT r.succ) ⊆ S_r.visitSet p Q i j :=
        fun _ ⟨htv, htr⟩ => ⟨htr, htv.2⟩
      exact hcov_r.mono_set hsub_r

/-! ### Proposition 1.1 (`p:occupation`) -/

/-- **Proposition 1.1 (`p:occupation`, general case).**
Fix `k_* ≥ 1`, `L₀, G, M ≥ 0`, and `a > 0`. There exists a constant `C` depending only on
`(k_*, L₀, G, M, a)` such that for every `k ≤ k_*`, every `GroupSystem k` with Lipschitz constant
`L₀` on a compact interval `J` of length `|J| ≤ 1`, and every `p, Q` satisfying
`‖g_i‖ ≤ G N^{-1/3}`, `∫_J ‖B_i‖ ≤ M Q`, `Q ≥ a N^{-1/3}`, and `p ≥ a / (N Q²)`,
the visit set \eqref{eq:visit} of every distinct pair `(i, j)` can be covered by at most `C`
intervals of length at most `p / Q`. -/
theorem proposition_1_1 (k_star : ℕ) (L₀ G M a : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hM : 0 ≤ M) (ha : 0 < a) :
    ∃ C : ℕ, ∀ (k : ℕ), k ≤ k_star →
      ∀ (S : GroupSystem k) (p Q : ℝ),
        S.L₀ = L₀ →
        S.t₁ - S.t₀ ≤ 1 →
        a * S.N ^ (-(1 / 3 : ℝ)) ≤ Q →
        a / (S.N * Q ^ 2) ≤ p →
        (∀ i, ∀ t ∈ S.J, ‖S.g i t‖ ≤ G * S.N ^ (-(1 / 3 : ℝ))) →
        (∀ i, ∫ t in S.t₀..S.t₁, ‖S.B i t‖ ≤ M * Q) →
        ∀ i j : Fin k, i ≠ j → CoveredByIntervals (S.visitSet p Q i j) C (p / Q) := by
  let C_of (k : ℕ) : ℕ := Classical.choose (occupation_ind k L₀ G a hL₀ hG ha M hM)
  refine ⟨∑ k : Fin (k_star + 1), C_of k.1, ?_⟩
  intro k hk S p Q hSL₀ hlen hQa hp hg hB i j hij
  have hQ : 0 < Q := lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos S.hN _)) hQa
  have hspec := Classical.choose_spec (occupation_ind k L₀ G a hL₀ hG ha M hM)
    S p Q hSL₀ hQ hp hg hB (Or.inr ⟨hlen, hQa⟩) i j hij
  have hle : C_of k ≤ ∑ r : Fin (k_star + 1), C_of r.1 :=
    Finset.single_le_sum (f := fun r : Fin (k_star + 1) => C_of r.1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hk⟩)
  exact hspec.mono_card hle

/-- **Proposition 1.1 (`p:occupation`, unperturbed case `L₀ = G = 0`).**
When `L₀ = G = 0`, the same covering bound holds on every compact interval `J` (without `|J| ≤ 1`)
and for every `Q > 0` (without `Q ≥ a N^{-1/3}`), with the same lower bound `p ≥ a / (N Q²)`. -/
theorem proposition_1_1_unperturbed (k_star : ℕ) (M a : ℝ)
    (hM : 0 ≤ M) (ha : 0 < a) :
    ∃ C : ℕ, ∀ (k : ℕ), k ≤ k_star →
      ∀ (S : GroupSystem k) (p Q : ℝ),
        S.L₀ = 0 →
        0 < Q →
        a / (S.N * Q ^ 2) ≤ p →
        (∀ i, ∀ t ∈ S.J, S.g i t = 0) →
        (∀ i, ∫ t in S.t₀..S.t₁, ‖S.B i t‖ ≤ M * Q) →
        ∀ i j : Fin k, i ≠ j → CoveredByIntervals (S.visitSet p Q i j) C (p / Q) := by
  let C_of (k : ℕ) : ℕ := Classical.choose (occupation_ind k 0 0 a le_rfl le_rfl ha M hM)
  refine ⟨∑ k : Fin (k_star + 1), C_of k.1, ?_⟩
  intro k hk S p Q hSL₀ hQ hp hg hB i j hij
  have hg' : ∀ l, ∀ t ∈ S.J, ‖S.g l t‖ ≤ 0 * S.N ^ (-(1 / 3 : ℝ)) := by
    intro l t ht; simp [hg l t ht]
  have hspec := Classical.choose_spec (occupation_ind k 0 0 a le_rfl le_rfl ha M hM)
    S p Q hSL₀ hQ hp hg' hB (Or.inl ⟨rfl, rfl⟩) i j hij
  have hle : C_of k ≤ ∑ r : Fin (k_star + 1), C_of r.1 :=
    Finset.single_le_sum (f := fun r : Fin (k_star + 1) => C_of r.1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hk⟩)
  exact hspec.mono_card hle

end Section1
end CoulombR3
