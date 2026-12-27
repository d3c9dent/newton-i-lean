import CoulombR3.Section2.DominantTrees
import CoulombR3.Section2.Remainder

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 400000

open CoulombR3.Section2
variable {K : ℕ} {δ : ℝ}

/-- First rank at which the threshold drops to `-60`. -/
noncomputable def firstSixty {K : ℕ} (hk : 1 ≤ K) (δ : ℝ) :=
  firstRank hk δ (-60)

lemma rankXi_pos : 0 < rankXi := by
  unfold rankXi
  positivity

lemma rankThreshold_double {K : ℕ} (hK : 1 ≤ K) (δ : ℝ) {j : ℕ} (hj : K ≤ j)
    (hj0 : 0 < j) :
    rankThreshold K δ (2 * j) =
      rankThreshold K δ j - rankXi * Real.log 2 := by
  have h2 : K ≤ 2 * j := le_trans hj (Nat.le_mul_of_pos_left j (by decide : 0 < 2))
  rw [rankThreshold_eq_top K hK δ j hj, rankThreshold_eq_top K hK δ (2 * j) h2]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj0
  have : ((2 * j : ℕ) : ℝ) / (K : ℝ) = 2 * ((j : ℝ) / (K : ℝ)) := by
    push_cast
    ring
  rw [this, Real.log_mul (by norm_num) (div_pos hjpos hKpos).ne']
  ring

lemma rank_drop_le_one {K : ℕ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1 / 10)
    (j : ℕ) :
    rankThreshold K δ j - rankThreshold K δ (j + 1) ≤ 1 := by
  have hK : (10 : ℝ) ≤ K := by exact_mod_cast hk
  exact (rank_step29 hk hd hu j).2.trans
    ((div_le_iff₀ (by linarith : (0 : ℝ) < K)).mpr (by linarith))

lemma rankThreshold_strictAnti {K : ℕ} (hk : 10 ≤ K) (hd : 0 < δ)
    (hu : δ < 1 / 10) : StrictAnti (rankThreshold K δ) :=
  strictAnti_nat_of_succ_lt fun j => sub_pos.mp (rank_step29 hk hd hu j).1

lemma first_pred_gt {K : ℕ} (hk : 1 ≤ K) (δ y : ℝ)
    (hpos : 0 < firstRank hk δ y) :
    y < rankThreshold K δ (firstRank hk δ y - 1) :=
  (first_spec hk δ y).2 _ (Nat.sub_lt hpos (by decide))

lemma G_lt_J60 {K : ℕ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1 / 10) :
    firstRank (K := K) (by omega) δ (-30) < firstSixty (K := K) (by omega) δ := by
  let G := firstRank (K := K) (by omega) δ (-30)
  let J := firstSixty (K := K) (by omega) δ
  have hKG : K < G := (rank_range29 hk hd hu).1
  have hGpos : 0 < G := lt_of_le_of_lt (Nat.zero_le K) hKG
  have hpred : (-30 : ℝ) < rankThreshold K δ (G - 1) :=
    first_pred_gt (by omega) δ (-30) hGpos
  have step := rank_drop_le_one hk hd hu (G - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hGpos)] at step
  have hGgt : (-60 : ℝ) < rankThreshold K δ G := by linarith
  by_contra! hle
  have anti := rankThreshold_strictAnti hk hd hu
  have hJ : rankThreshold K δ J ≤ -60 :=
    (first_spec (K := K) (by omega) δ (-60)).1
  have : rankThreshold K δ G ≤ rankThreshold K δ J := anti.antitone hle
  linarith

lemma G_add_four_le_J60 {K : ℕ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1 / 10) :
    firstRank (K := K) (by omega) δ (-30) + 4 ≤
      firstSixty (K := K) (by omega) δ := by
  let G := firstRank (K := K) (by omega) δ (-30)
  let J := firstSixty (K := K) (by omega) δ
  have hKG : K < G := (rank_range29 hk hd hu).1
  have hGpos : 0 < G := lt_of_le_of_lt (Nat.zero_le K) hKG
  have hpred : (-30 : ℝ) < rankThreshold K δ (G - 1) :=
    first_pred_gt (by omega) δ (-30) hGpos
  have step (i : ℕ) := rank_drop_le_one hk hd hu i
  have hdrop :
      rankThreshold K δ (G - 1) - rankThreshold K δ (G + 4) ≤ 5 := by
    have e1 := step (G - 1)
    have e2 := step G
    have e3 := step (G + 1)
    have e4 := step (G + 2)
    have e5 := step (G + 3)
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hGpos)] at e1
    linarith
  have hgt : (-60 : ℝ) < rankThreshold K δ (G + 4) := by
    linarith
  by_contra! hle
  have hlt : J < G + 4 := hle
  have anti := rankThreshold_strictAnti hk hd hu
  have hJle : rankThreshold K δ J ≤ -60 :=
    (first_spec (K := K) (by omega) δ (-60)).1
  have : rankThreshold K δ (G + 4) < rankThreshold K δ J := anti hlt
  linarith

lemma J60_gt_K {K : ℕ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1 / 10) :
    K < firstSixty (K := K) (by omega) δ :=
  lt_trans (rank_range29 hk hd hu).1 (G_lt_J60 hk hd hu)

lemma threshold_J60_gt {K : ℕ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1 / 10) :
    (-61 : ℝ) < rankThreshold K δ (firstSixty (K := K) (by omega) δ) := by
  let J := firstSixty (K := K) (by omega) δ
  have hJpos : 0 < J := lt_of_le_of_lt (Nat.zero_le K) (J60_gt_K hk hd hu)
  have hpred : (-60 : ℝ) < rankThreshold K δ (J - 1) :=
    first_pred_gt (by omega) δ (-60) hJpos
  have step := rank_drop_le_one hk hd hu (J - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hJpos)] at step
  linarith

lemma two_J60_lt_R {K : ℕ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1 / 10) :
    2 * firstSixty (K := K) (by omega) δ <
      firstRank (K := K) (by omega) δ (-64) := by
  let J := firstSixty (K := K) (by omega) δ
  let R := firstRank (K := K) (by omega) δ (-64)
  have hKJ : K ≤ J := (J60_gt_K hk hd hu).le
  have hJpos : 0 < J := lt_of_le_of_lt (Nat.zero_le K) (J60_gt_K hk hd hu)
  have ht := threshold_J60_gt hk hd hu
  have hlog : rankXi * Real.log 2 ≤ 1 := by
    have hξ : rankXi ≤ 1 := by
      unfold rankXi
      norm_num
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
    have hξ0 := rankXi_pos.le
    nlinarith
  have hdouble := rankThreshold_double (K := K) (by omega) δ hKJ hJpos
  have hgt : (-64 : ℝ) < rankThreshold K δ (2 * J) := by
    rw [hdouble]
    linarith
  by_contra! hle
  have anti := rankThreshold_strictAnti hk hd hu
  have hR : rankThreshold K δ R ≤ -64 :=
    (first_spec (K := K) (by omega) δ (-64)).1
  have : rankThreshold K δ (2 * J) ≤ rankThreshold K δ R := anti.antitone hle
  linarith

lemma J60_add_G_add_four_le_R {K : ℕ} (hk : 10 ≤ K) (hd : 0 < δ)
    (hu : δ < 1 / 10) :
    firstSixty (K := K) (by omega) δ +
        firstRank (K := K) (by omega) δ (-30) + 4 ≤
      firstRank (K := K) (by omega) δ (-64) := by
  have h1 := G_add_four_le_J60 hk hd hu
  have h2 := two_J60_lt_R hk hd hu
  omega

end
end NewtonI.Outside
