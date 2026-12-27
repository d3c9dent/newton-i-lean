import NewtonI.Net.Density

/-! Newton-I, §3.1. Adapted from CoulombR3.Section1.{Defs,Weights,Net}.
The code scale N is the square of the particle number Z. Interactions are
attractive and the graph can be an arbitrary retained subset. -/
open scoped BigOperators Classical
open MeasureTheory Set
open CoulombR3.Section1 hiding
  GroupSystem TestGroup intervalB intervalB_mono
  intervalB_nonneg badDyadicInterval goodDyadicInterval dyadInterval_subset_J
  goodDyadicInterval_of_parent goodDyadicInterval_of_ancestor_add goodDyadic_leaves_disjoint_of_level_le good_dyadic_level_depth
  card_bad_dyadicLevelNodes_le
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 1600000

lemma goodDyadicInterval_of_parent {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {m j : ℕ} (hm : 1 ≤ m) (hj : j < 2 ^ m)
    (h : goodDyadicInterval TG δ (m - 1) (j / 2)) :
    goodDyadicInterval TG δ m j := by
  obtain ⟨hlen_parent, hB_parent⟩ := h
  have hle : dyadicLeft TG.t₁ m j ≤ dyadicRight TG.t₁ m j :=
    dyadicLeft_le_right hs.le m j
  have hsub : dyadInterval TG.t₁ m j ⊆ dyadInterval TG.t₁ (m - 1) (j / 2) :=
    dyadInterval_subset_parent hs.le hm hj
  have hlen_le : dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j ≤
      dyadicRight TG.t₁ (m - 1) (j / 2) - dyadicLeft TG.t₁ (m - 1) (j / 2) := by
    rw [dyadic_length, dyadic_length]
    have hpow : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.sub_le m 1)
    exact div_le_div_of_nonneg_left hs.le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m - 1)) hpow
  have hjparent : j / 2 < 2 ^ (m - 1) := by
    apply Nat.div_lt_of_lt_mul
    have hpowm : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm' : m = (m - 1) + 1 := by omega
      calc 2 ^ m = 2 ^ ((m - 1) + 1) := congrArg (fun n => 2 ^ n) hm'
        _ = 2 ^ (m - 1) * 2 := pow_succ _ _
        _ = 2 * 2 ^ (m - 1) := by ring
    rw [← hpowm]
    exact hj
  have hJchild : Icc (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ⊆ TG.J := by
    rw [← dyadInterval_eq_Icc_dyadic]
    exact dyadInterval_subset_J TG hs hj
  have hJparent : Icc (dyadicLeft TG.t₁ (m - 1) (j / 2))
      (dyadicRight TG.t₁ (m - 1) (j / 2)) ⊆ TG.J := by
    rw [← dyadInterval_eq_Icc_dyadic]
    exact dyadInterval_subset_J TG hs hjparent
  have hBmono : intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ≤
      intervalB TG.toGroupSystem (dyadicLeft TG.t₁ (m - 1) (j / 2))
        (dyadicRight TG.t₁ (m - 1) (j / 2)) := by
    refine intervalB_mono TG.toGroupSystem hle ?_ hJparent
    rwa [dyadInterval_eq_Icc_dyadic, dyadInterval_eq_Icc_dyadic] at hsub
  have hBchild_nn : 0 ≤ intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j)
      (dyadicRight TG.t₁ m j) := intervalB_nonneg TG.toGroupSystem hle hJchild
  have hBparent_nn : 0 ≤ intervalB TG.toGroupSystem (dyadicLeft TG.t₁ (m - 1) (j / 2))
      (dyadicRight TG.t₁ (m - 1) (j / 2)) :=
    intervalB_nonneg TG.toGroupSystem (dyadicLeft_le_right hs.le (m - 1) (j / 2)) hJparent
  have hprod : (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ^ 2 *
        intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ≤
      (dyadicRight TG.t₁ (m - 1) (j / 2) - dyadicLeft TG.t₁ (m - 1) (j / 2)) ^ 2 *
        intervalB TG.toGroupSystem (dyadicLeft TG.t₁ (m - 1) (j / 2))
          (dyadicRight TG.t₁ (m - 1) (j / 2)) := by
    have hlen_nn : 0 ≤ dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j := by
      rw [dyadic_length]; positivity
    calc (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ^ 2 *
          intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j)
        ≤ (dyadicRight TG.t₁ (m - 1) (j / 2) - dyadicLeft TG.t₁ (m - 1) (j / 2)) ^ 2 *
          intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) := by
            refine mul_le_mul_of_nonneg_right ?_ hBchild_nn
            exact pow_le_pow_left₀ hlen_nn hlen_le 2
      _ ≤ (dyadicRight TG.t₁ (m - 1) (j / 2) - dyadicLeft TG.t₁ (m - 1) (j / 2)) ^ 2 *
          intervalB TG.toGroupSystem (dyadicLeft TG.t₁ (m - 1) (j / 2))
            (dyadicRight TG.t₁ (m - 1) (j / 2)) := by
            refine mul_le_mul_of_nonneg_left hBmono (by positivity)
  exact ⟨hlen_le.trans hlen_parent, hprod.trans hB_parent⟩

lemma goodDyadicInterval_of_ancestor_add {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {m d j : ℕ} (hj : j < 2 ^ (m + d))
    (hgood : goodDyadicInterval TG δ m (j / 2 ^ d)) :
    goodDyadicInterval TG δ (m + d) j := by
  induction d generalizing j with
  | zero =>
      simpa using hgood
  | succ d ih =>
      have hpow : 2 ^ (m + (d + 1)) = 2 * 2 ^ (m + d) := by
        rw [show m + (d + 1) = (m + d) + 1 by omega, pow_succ, mul_comm]
      have hj2 : j / 2 < 2 ^ (m + d) := by
        apply Nat.div_lt_of_lt_mul
        rwa [hpow] at hj
      have hanc : (j / 2) / 2 ^ d = j / 2 ^ (d + 1) := by
        rw [Nat.div_div_eq_div_mul,
          show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ, mul_comm]]
      have hgoodparent : goodDyadicInterval TG δ m ((j / 2) / 2 ^ d) := by
        rw [hanc]
        exact hgood
      have hparent := ih (j := j / 2) hj2 hgoodparent
      have hlevel : 1 ≤ m + (d + 1) := by omega
      have hparchild : goodDyadicInterval TG δ (m + (d + 1) - 1) (j / 2) := by
        have hleveleq : m + (d + 1) - 1 = m + d := by omega
        rw [hleveleq]
        exact hparent
      exact goodDyadicInterval_of_parent TG hs hlevel hj hparchild

lemma goodDyadic_leaves_disjoint_of_level_le {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {p q : ℕ × ℕ}
    (_hpj : p.2 < 2 ^ p.1) (hqj : q.2 < 2 ^ q.1)
    (hgp : goodDyadicInterval TG δ p.1 p.2)
    (_hppar : p.1 = 0 ∨ ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2))
    (_hgq : goodDyadicInterval TG δ q.1 q.2)
    (hqpar : q.1 = 0 ∨ ¬ goodDyadicInterval TG δ (q.1 - 1) (q.2 / 2))
    (hle : p.1 ≤ q.1) (hpq : p ≠ q) :
    Disjoint (Ioo (dyadicLeft TG.t₁ p.1 p.2) (dyadicRight TG.t₁ p.1 p.2))
      (Ioo (dyadicLeft TG.t₁ q.1 q.2) (dyadicRight TG.t₁ q.1 q.2)) := by
  rw [Set.disjoint_left]
  intro x hxp hxq
  rcases eq_or_lt_of_le hle with hEq | hLt
  · rw [← hEq] at hxq
    have hij : p.2 = q.2 := by
      by_contra hne
      have hdisj := dyadInterval_disjoint_of_ne (s := TG.t₁) hs (m := p.1)
        (j := p.2) (j' := q.2) hne
      exact (Set.disjoint_left.mp hdisj hxp) hxq
    exact hpq (Prod.ext hEq hij)
  · have hq1 : 1 ≤ q.1 := by omega
    have hqpar_lt : q.2 / 2 < 2 ^ (q.1 - 1) := by
      apply Nat.div_lt_of_lt_mul
      have hpow : 2 ^ q.1 = 2 * 2 ^ (q.1 - 1) := by
        have hq : q.1 = (q.1 - 1) + 1 := by omega
        calc 2 ^ q.1 = 2 ^ ((q.1 - 1) + 1) := congrArg (fun n => 2 ^ n) hq
          _ = 2 ^ (q.1 - 1) * 2 := pow_succ _ _
          _ = 2 * 2 ^ (q.1 - 1) := by ring
      simpa [hpow] using hqj
    have hpar_sub : dyadInterval TG.t₁ q.1 q.2 ⊆
        dyadInterval TG.t₁ (q.1 - 1) (q.2 / 2) :=
      dyadInterval_subset_parent hs.le hq1 hqj
    have hIoo_qpar : x ∈ Ioo (dyadicLeft TG.t₁ (q.1 - 1) (q.2 / 2))
        (dyadicRight TG.t₁ (q.1 - 1) (q.2 / 2)) := by
      have hsubIoo := Ioo_subset_Ioo_of_Icc_subset
        (dyadicLeft_le_right hs.le q.1 q.2)
        (by simpa only [dyadInterval_eq_Icc_dyadic] using hpar_sub)
      exact hsubIoo hxq
    let d := (q.1 - 1) - p.1
    let k := (q.2 / 2) / 2 ^ d
    have hake : q.2 / 2 < 2 ^ (p.1 + d) := by
      have hd : p.1 + d = q.1 - 1 := by omega
      rwa [hd]
    have hanc_qpar : dyadInterval TG.t₁ (q.1 - 1) (q.2 / 2) ⊆
        dyadInterval TG.t₁ p.1 k := by
      have h := dyadInterval_subset_ancestor (s := TG.t₁) hs.le
        (m := p.1) (d := d) (j := q.2 / 2) hake
      rwa [show p.1 + d = q.1 - 1 by omega] at h
    have hIoo_k : x ∈ Ioo (dyadicLeft TG.t₁ p.1 k) (dyadicRight TG.t₁ p.1 k) := by
      have hsubIoo := Ioo_subset_Ioo_of_Icc_subset
        (dyadicLeft_le_right hs.le (q.1 - 1) (q.2 / 2))
        (by simpa only [dyadInterval_eq_Icc_dyadic] using hanc_qpar)
      exact hsubIoo hIoo_qpar
    have hk : k = p.2 := by
      by_contra hne
      have hdisj := dyadInterval_disjoint_of_ne (s := TG.t₁) hs (m := p.1)
        (j := p.2) (j' := k) (Ne.symm hne)
      exact (Set.disjoint_left.mp hdisj hxp) hIoo_k
    have hgoodpar : goodDyadicInterval TG δ (q.1 - 1) (q.2 / 2) := by
      have hgoodanc : goodDyadicInterval TG δ p.1 k := by
        rw [hk]
        exact hgp
      have h := goodDyadicInterval_of_ancestor_add TG hs
        (m := p.1) (d := d) (j := q.2 / 2) hake hgoodanc
      rwa [show p.1 + d = q.1 - 1 by omega] at h
    rcases hqpar with hq0 | hqnot
    · omega
    · exact hqnot hgoodpar

lemma good_dyadic_level_depth {k : ℕ} (TG : TestGroup k) {δ CB : ℝ}
    (hs : 0 < TG.t₁) (hδ1 : TG.N⁻¹ ≤ δ) (hCB : 0 ≤ CB)
    (hBbound : ∀ (m j : ℕ), j < 2 ^ m →
      intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ≤ CB * TG.N ^ 2)
    {j : ℕ} (hj : j < 2 ^ dyadicDepth TG.N CB) :
    goodDyadicInterval TG δ (dyadicDepth TG.N CB) j := by
  let D := dyadicDepth TG.N CB
  let X : ℝ := TG.N * (1 + Real.sqrt CB)
  have hNpos : 0 < TG.N := TG.hN
  have hXpos : 0 < X := by
    have hsqrt : 0 ≤ Real.sqrt CB := Real.sqrt_nonneg CB
    have h1 : (0 : ℝ) < 1 + Real.sqrt CB := by linarith
    exact mul_pos hNpos h1
  have hXpow : X ≤ (2 : ℝ) ^ D := le_pow_two_of_logb hXpos
  have h2Dpos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have h2DgeN : TG.N ≤ (2 : ℝ) ^ D := by
    have hsqrt : 0 ≤ Real.sqrt CB := Real.sqrt_nonneg CB
    have h1 : TG.N ≤ X := by
      have : X = TG.N * (1 + Real.sqrt CB) := rfl
      nlinarith
    exact h1.trans hXpow
  have hδN : 1 ≤ δ * TG.N := by
    have := mul_le_mul_of_nonneg_right hδ1 hNpos.le
    rwa [inv_mul_cancel₀ (ne_of_gt hNpos)] at this
  have hlen_le_delta : dyadicRight TG.t₁ D j - dyadicLeft TG.t₁ D j ≤ δ := by
    rw [dyadic_length]
    have h1 : TG.t₁ / (2 : ℝ) ^ D ≤ TG.t₁ / TG.N :=
      div_le_div_of_nonneg_left hs.le hNpos h2DgeN
    have h2 : TG.t₁ / TG.N ≤ 1 / TG.N :=
      div_le_div_of_nonneg_right TG.s_le_one hNpos.le
    have h3 : 1 / TG.N ≤ δ := by
      rw [div_le_iff₀ hNpos]
      exact hδN
    exact h1.trans (h2.trans h3)
  have hIle : intervalB TG.toGroupSystem (dyadicLeft TG.t₁ D j) (dyadicRight TG.t₁ D j) ≤
      CB * TG.N ^ 2 := hBbound D j hj
  have hlen_sq_le : (dyadicRight TG.t₁ D j - dyadicLeft TG.t₁ D j) ^ 2 ≤
      (1 / (2 : ℝ) ^ D) ^ 2 := by
    rw [dyadic_length]
    have hdiv : TG.t₁ / (2 : ℝ) ^ D ≤ 1 / (2 : ℝ) ^ D :=
      div_le_div_of_nonneg_right TG.s_le_one h2Dpos.le
    have hnonneg : 0 ≤ TG.t₁ / (2 : ℝ) ^ D := by positivity
    exact pow_le_pow_left₀ hnonneg hdiv 2
  have hBnn : 0 ≤ intervalB TG.toGroupSystem (dyadicLeft TG.t₁ D j)
      (dyadicRight TG.t₁ D j) := by
    refine intervalB_nonneg TG.toGroupSystem (dyadicLeft_le_right hs.le D j) ?_
    rw [← dyadInterval_eq_Icc_dyadic]
    exact dyadInterval_subset_J TG hs hj
  have hprod_le : (dyadicRight TG.t₁ D j - dyadicLeft TG.t₁ D j) ^ 2 *
        intervalB TG.toGroupSystem (dyadicLeft TG.t₁ D j) (dyadicRight TG.t₁ D j) ≤
      (1 / (2 : ℝ) ^ D) ^ 2 * (CB * TG.N ^ 2) := by
    calc (dyadicRight TG.t₁ D j - dyadicLeft TG.t₁ D j) ^ 2 *
          intervalB TG.toGroupSystem (dyadicLeft TG.t₁ D j) (dyadicRight TG.t₁ D j)
        ≤ (1 / (2 : ℝ) ^ D) ^ 2 *
          intervalB TG.toGroupSystem (dyadicLeft TG.t₁ D j) (dyadicRight TG.t₁ D j) := by
            exact mul_le_mul_of_nonneg_right hlen_sq_le hBnn
      _ ≤ (1 / (2 : ℝ) ^ D) ^ 2 * (CB * TG.N ^ 2) := by
            exact mul_le_mul_of_nonneg_left hIle (by positivity)
  have hfinal : (1 / (2 : ℝ) ^ D) ^ 2 * (CB * TG.N ^ 2) ≤ 1 := by
    have hsq : TG.N * Real.sqrt CB ≤ (2 : ℝ) ^ D := by
      have hsqrt : 0 ≤ Real.sqrt CB := Real.sqrt_nonneg CB
      have hle1 : TG.N * Real.sqrt CB ≤ TG.N * (1 + Real.sqrt CB) := by
        have : TG.N * (1 + Real.sqrt CB) = TG.N + TG.N * Real.sqrt CB := by ring
        nlinarith
      exact hle1.trans hXpow
    have hNsqCB : TG.N ^ 2 * CB ≤ ((2 : ℝ) ^ D) ^ 2 := by
      have hnonneg : 0 ≤ TG.N * Real.sqrt CB := by positivity
      have hsq2 : (TG.N * Real.sqrt CB) ^ 2 ≤ ((2 : ℝ) ^ D) ^ 2 :=
        pow_le_pow_left₀ hnonneg hsq 2
      have hsqrt_sq : (Real.sqrt CB) ^ 2 = CB := Real.sq_sqrt hCB
      nlinarith [hsq2, hsqrt_sq]
    have hden : (0 : ℝ) < ((2 : ℝ) ^ D) ^ 2 := by positivity
    have heq : (1 / (2 : ℝ) ^ D) ^ 2 * (CB * TG.N ^ 2) =
        (CB * TG.N ^ 2) / ((2 : ℝ) ^ D) ^ 2 := by
      field_simp [ne_of_gt h2Dpos]
    rw [heq, div_le_one hden]
    nlinarith [hNsqCB]
  exact ⟨hlen_le_delta, hprod_le.trans hfinal⟩

lemma card_bad_dyadicLevelNodes_le {k : ℕ} (TG : TestGroup k) (m : ℕ) (Cbad : ℕ)
    (h : (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j)).card ≤
      Cbad) :
    ((dyadicLevelNodes m).filter
      (fun p : ℕ × ℕ => badDyadicInterval TG p.1 p.2)).card ≤ Cbad := by
  have hEq : (dyadicLevelNodes m).filter
      (fun p : ℕ × ℕ => badDyadicInterval TG p.1 p.2) =
      (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j)).image
        (fun j : Fin (2 ^ m) => (m, (j : ℕ))) := by
    unfold dyadicLevelNodes
    rw [Finset.filter_image]
  rw [hEq, Finset.card_image_of_injective]
  · exact h
  · intro a b hab
    exact Fin.ext (by simpa using congrArg Prod.snd hab)

end
end NewtonI.Net
