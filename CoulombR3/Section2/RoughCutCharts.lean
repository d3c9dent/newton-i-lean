import CoulombR3.Section2.RoughCutDensity

/-! A quantitative cube cover for the first velocity at a good cut. -/

open Set Metric
open scoped BigOperators

namespace CoulombR3.Section2
open CoulombR3.Section1

set_option maxHeartbeats 4200000 in
/-- Cubes of side (h) cover a fixed velocity ball, with diameter at
most (3h) and at most ((2R/h+1)^3) cubes. -/
theorem rough_velocity_cube_cover {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h) :
    ∃ (n : ℕ) (chart : Fin n → Set R3),
      (∀ i, MeasurableSet (chart i)) ∧ closedBall 0 R ⊆ ⋃ i, chart i ∧
      (∀ i, ∀ x ∈ chart i, ∀ y ∈ chart i, ‖y - x‖ ≤ 3 * h) ∧
      (n : ℝ) ≤ (2 * R / h + 1) ^ 3 := by
  let m := ⌊2 * R / h⌋₊ + 1
  let n := m ^ 3
  let ix : (Fin 3 → Fin m) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp [n])
  let edge (j : Fin m) := -R + (j : ℝ) * h
  let box (j : Fin 3 → Fin m) : Set R3 := {v | ∀ k, v k ∈ Icc (edge (j k)) (edge (j k) + h)}
  refine ⟨n, fun i => box (ix.symm i), ?_, ?_, ?_, ?_⟩
  · intro i
    have he : box (ix.symm i) = ⋂ k : Fin 3,
        (fun v : R3 => v k) ⁻¹' Icc (edge (ix.symm i k)) (edge (ix.symm i k) + h) := by
      ext v
      simp [box]
    change MeasurableSet (box (ix.symm i))
    rw [he]
    exact MeasurableSet.iInter fun k =>
      (EuclideanSpace.proj k).continuous.measurable measurableSet_Icc
  · intro v hv
    have hnorm : ‖v‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hv
    have hcoord (k : Fin 3) : -R ≤ v k ∧ v k ≤ R := by
      have hb := (PiLp.norm_apply_le v k).trans hnorm
      rw [Real.norm_eq_abs] at hb
      exact abs_le.mp hb
    let j (k : Fin 3) : Fin m :=
      ⟨⌊(v k + R) / h⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
        (by linarith [(hcoord k).2] : v k + R ≤ 2 * R) hh.le))⟩
    refine mem_iUnion.mpr ⟨ix j, ?_⟩
    change v ∈ box (ix.symm (ix j))
    rw [ix.symm_apply_apply]
    intro k
    have hn : 0 ≤ v k + R := by linarith [(hcoord k).1]
    have hlo := (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg hn hh.le))
    have hhi := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one ((v k + R) / h))
    change -R + (⌊(v k + R) / h⌋₊ : ℝ) * h ≤ v k ∧
      v k ≤ -R + (⌊(v k + R) / h⌋₊ : ℝ) * h + h
    exact ⟨by linarith, by linarith⟩
  · intro i x hx y hy
    change ∀ k, _ at hx hy
    have hd (k : Fin 3) : |(y - x) k| ≤ h := by
      change |y k - x k| ≤ h
      exact abs_le.2 ⟨by linarith [(hx k).2, (hy k).1], by linarith [(hy k).2, (hx k).1]⟩
    rw [PiLp.norm_eq_of_L2]
    apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _k : Fin 3, h^2 :=
        Finset.sum_le_sum fun k _ => by
          simpa only [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd k) 2
      (∑ _k : Fin 3, h^2) = 3 * h ^ 2 := by simp [Finset.sum_const]
      _ ≤ _ := by nlinarith [sq_nonneg h]
  · have hm : (m : ℝ) ≤ 2 * R / h + 1 := by
      change ((⌊2 * R / h⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * R / h + 1
      rw [Nat.cast_add, Nat.cast_one]
      have hq : 0 ≤ 2 * R / h := div_nonneg (mul_nonneg (by norm_num) hR) hh.le
      linarith only [Nat.floor_le hq]
    change ((m ^ 3 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3

/-- For a fixed Taylor remainder constant the good cut uses only
(O(\delta^{-3})) injective first-velocity charts. -/
theorem rough_good_cut_charts {R L δ : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ (ρ : ℝ) (n : ℕ) (charts : Fin n → Set R3),
      L * ρ < δ ∧ (∀ i, MeasurableSet (charts i)) ∧ closedBall 0 R ⊆ ⋃ i, charts i ∧
      (∀ i, ∀ x ∈ charts i, ∀ y ∈ charts i, ‖y - x‖ ≤ ρ) ∧
      (n : ℝ) ≤ (12 * R * (1 + L) + 1) ^ 3 * (δ ^ 3)⁻¹ := by
  let h := δ / (6 * (1 + L))
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨n, charts, hm, hc, hd, hn⟩ := rough_velocity_cube_cover hR hh
  refine ⟨3 * h, n, charts, ?_, hm, hc, hd, hn.trans ?_⟩
  · dsimp [h]
    rw [show L * (3 * (δ / (6 * (1 + L)))) = (L * 3 * δ) / (6 * (1 + L)) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith only [hδ, mul_nonneg hL hδ.le]
  · have hle : 2 * R / h + 1 ≤ (12 * R * (1 + L) + 1) / δ := by
      dsimp [h]
      rw [div_div_eq_mul_div]
      apply (le_div_iff₀ hδ).2
      rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul]
      linarith only [hδ1, show 2 * R * (6 * (1 + L)) = 12 * R * (1 + L) by ring]
    refine (pow_le_pow_left₀ (by positivity) hle 3).trans_eq ?_
    rw [div_pow, div_eq_mul_inv]

end CoulombR3.Section2
