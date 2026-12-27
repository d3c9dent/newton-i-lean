import NewtonI.Reduce.Ranks
import CoulombR3.Section2.DominantTrees
import CoulombR3.Section2.DominantBoundary

open Filter
open scoped Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

/-- Rank thresholds at and above `K` do not depend on `δ`. -/
lemma rankThreshold_of_ge {K : ℕ} (hK : 1 ≤ K) (δ : ℝ) {j : ℕ} (hj : K ≤ j) :
    rankThreshold K δ j =
      -(1 / 20 : ℝ) - rankXi * Real.log ((j : ℝ) / (K : ℝ)) :=
  rankThreshold_eq_top K hK δ j hj

/-- On the initial segment the threshold stays at least `-1/20`. -/
lemma rankThreshold_ge_neg {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hd : 0 ≤ δ)
    {j : ℕ} (hj : j ≤ K) :
    -(1 / 20 : ℝ) ≤ rankThreshold K δ j := by
  have hp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hjK : (j : ℝ) ≤ K := Nat.cast_le.mpr hj
  unfold rankThreshold
  rw [ite_eq_left hj]
  have hcoef : 0 ≤ 1 + δ + 1 / 20 := by linarith
  have : (1 + δ + 1 / 20) * (j : ℝ) / (K : ℝ) ≤ 1 + δ + 1 / 20 := by
    rw [div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left hjK hcoef
  linarith

/-- The first rank at a level strictly below `-1/20` is independent of `δ`. -/
lemma firstRank_indep {K : ℕ} (hk : 1 ≤ K) {δ δ' y : ℝ} (hy : y < -1 / 20)
    (hd : 0 ≤ δ) (hd' : 0 ≤ δ') :
    firstRank hk δ y = firstRank hk δ' y := by
  have hgt {ε : ℝ} (hε : 0 ≤ ε) : K < firstRank hk ε y := by
    by_contra! hle
    have ht := (first_spec hk ε y).1
    have := rankThreshold_ge_neg hk hε hle
    linarith
  apply le_antisymm
  · refine Nat.find_min' (threshold_reached hk δ y) ?_
    have hK : K ≤ firstRank hk δ' y := (hgt hd').le
    have hK' : K ≤ firstRank hk δ' y := hK
    rw [rankThreshold_of_ge hk δ hK, ← rankThreshold_of_ge hk δ' hK']
    exact (first_spec hk δ' y).1
  · refine Nat.find_min' (threshold_reached hk δ' y) ?_
    have hK : K ≤ firstRank hk δ y := (hgt hd).le
    rw [rankThreshold_of_ge hk δ' hK, ← rankThreshold_of_ge hk δ hK]
    exact (first_spec hk δ y).1

lemma firstRank_gt_K {K : ℕ} (hk : 1 ≤ K) {δ y : ℝ} (hy : y < -1 / 20)
    (hd : 0 ≤ δ) : K < firstRank hk δ y := by
  by_contra! hle
  have ht := (first_spec hk δ y).1
  have := rankThreshold_ge_neg hk hd hle
  linarith

/-- Coarse first-rank cutoff `G`, independent of the later rank exponent. -/
noncomputable def coarseG (K : ℕ) (hk : 10 ≤ K) : ℕ :=
  firstRank (K := K) (by omega) (1 / 20) (-30)

/-- Coarse last-rank cutoff `R`, independent of the later rank exponent. -/
noncomputable def coarseR (K : ℕ) (hk : 10 ≤ K) : ℕ :=
  firstRank (K := K) (by omega) (1 / 20) (-64)

lemma coarseG_eq {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) :
    firstRank (K := K) (by omega) δ (-30) = coarseG K hk :=
  firstRank_indep (by omega) (by norm_num) hd.le (by norm_num)

lemma coarseR_eq {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) :
    firstRank (K := K) (by omega) δ (-64) = coarseR K hk :=
  firstRank_indep (by omega) (by norm_num) hd.le (by norm_num)

lemma coarse_range {K : ℕ} (hk : 10 ≤ K) :
    K < coarseG K hk ∧ 100 ≤ coarseR K hk ∧ 4 * coarseG K hk ≤ coarseR K hk := by
  simpa [coarseG, coarseR] using
    rank_range29 hk (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num)

lemma coarseR_two {K : ℕ} (hk : 10 ≤ K) : 2 ≤ coarseR K hk :=
  le_trans (by decide : 2 ≤ 100) (coarse_range hk).2.1

/-- Uniform positive rank drop, valid for every `0 < δ < 1/10`. -/
noncomputable def uniformDrop (K R : ℕ) : ℝ :=
  min ((21 / 20 : ℝ) / (K : ℝ))
    (rankXi * Real.log ((R : ℝ) / ((R - 1 : ℕ) : ℝ)))

lemma uniformDrop_pos {K R : ℕ} (hK : 1 ≤ K) (hR : 2 ≤ R) : 0 < uniformDrop K R := by
  have hp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hR1 : 1 ≤ R - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hR)
  have hden : (0 : ℝ) < (R - 1 : ℕ) := Nat.cast_pos.mpr hR1
  have hratio : (1 : ℝ) < (R : ℝ) / ((R - 1 : ℕ) : ℝ) := by
    rw [one_lt_div hden]
    exact_mod_cast Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 2) hR) (by decide : 0 < 1)
  have hξ : 0 < rankXi := by unfold rankXi; positivity
  exact lt_min (div_pos (by norm_num) hp) (mul_pos hξ (Real.log_pos hratio))

lemma rank_drop_ge_uniform {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ)
    {j : ℕ} (hj : j < coarseR K hk) :
    uniformDrop K (coarseR K hk) ≤
      rankThreshold K δ j - rankThreshold K δ (j + 1) := by
  have hR2 := coarseR_two hk
  have hp : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hξ : 0 < rankXi := by unfold rankXi; positivity
  by_cases h : j < K
  · have hlin :
        rankThreshold K δ j - rankThreshold K δ (j + 1) =
          (1 + δ + 1 / 20) / (K : ℝ) := by
      simp only [rankThreshold, ite_eq_left (show j ≤ K by omega),
        ite_eq_left (show j + 1 ≤ K by omega), Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hlow : (21 / 20 : ℝ) / (K : ℝ) ≤ (1 + δ + 1 / 20) / (K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hp.le
    exact (min_le_left _ _).trans (hlow.trans_eq hlin.symm)
  · have hjK : K ≤ j := Nat.le_of_not_gt h
    have hdrop :
        rankThreshold K δ j - rankThreshold K δ (j + 1) =
          rankXi * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
      rw [rankThreshold_of_ge (by omega) δ hjK,
        rankThreshold_of_ge (by omega) δ (Nat.le_succ_of_le hjK)]
      have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have hKpos : (0 : ℝ) < K := hp
      rw [Real.log_div (by positivity) hKpos.ne',
        Real.log_div (by positivity) hKpos.ne',
        Real.log_div (by positivity) hjpos.ne']
      ring
    have hR1 : 1 ≤ coarseR K hk - 1 :=
      Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hR2)
    have hden : (0 : ℝ) < (coarseR K hk - 1 : ℕ) := Nat.cast_pos.mpr hR1
    have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hratio :
        (coarseR K hk : ℝ) / ((coarseR K hk - 1 : ℕ) : ℝ) ≤
          ((j + 1 : ℕ) : ℝ) / (j : ℝ) := by
      have hjR : j + 1 ≤ coarseR K hk := Nat.succ_le_of_lt hj
      have : (j : ℝ) ≤ (coarseR K hk - 1 : ℕ) := by
        exact_mod_cast (Nat.le_sub_one_of_lt hj)
      rw [div_le_div_iff₀ hden hjpos]
      have h1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by simp
      have h2 : (coarseR K hk : ℝ) = ((coarseR K hk - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hR2)).symm
      nlinarith
    have hlog := Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) hden) hratio
    have := mul_le_mul_of_nonneg_left hlog hξ.le
    exact (min_le_right _ _).trans (this.trans_eq hdrop.symm)

/-- A tilt parameter chosen before `δ`, using the uniform drop and a dummy
rank cutoff `R`. -/
lemma exists_uniform_alpha {K : ℕ} (hk : 10 ≤ K) {u : ℝ} (hu : 0 < u) :
    ∃ α : ℝ, 0 < α ∧ α < u ∧ α * (coarseR K hk : ℝ) < 1 ∧
      α < uniformDrop K (coarseR K hk) := by
  have hR : 0 < (coarseR K hk : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (coarseR_two hk))
  have hdrop := uniformDrop_pos (K := K) (R := coarseR K hk) (by omega) (coarseR_two hk)
  refine ⟨min (u / 2) (min (uniformDrop K (coarseR K hk) / 2) (1 / (2 * coarseR K hk))),
    ?_, ?_, ?_, ?_⟩
  · exact lt_min (half_pos hu) (lt_min (half_pos hdrop) (by positivity))
  · exact (min_le_left _ _).trans_lt (half_lt_self hu)
  · have hα : min (u / 2) (min (uniformDrop K (coarseR K hk) / 2)
        (1 / (2 * coarseR K hk))) ≤ 1 / (2 * coarseR K hk) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (coarseR K hk))
    have hhalf : (1 / (2 * coarseR K hk)) * (coarseR K hk : ℝ) = 1 / 2 := by
      field_simp
    linarith
  · exact (min_le_right _ _).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hdrop))

end
end NewtonI.Physical
