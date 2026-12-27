import NewtonI.Start.Records
import NewtonI.Start.Series
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartMass.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


lemma graphFee_pos (k : ℕ) : 0 < graphFee k := by
  have p := rate_pos k
  unfold graphFee; positivity

lemma vertex_series (n k : ℕ) (hn : 1 ≤ (n:ℝ)) {P : ℝ} (hp : 0 ≤ P)
    (budget : labelRate k * n * P ≤ 1/2) :
    (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ) * sizeFee k P j) ≤ graphFee k * n := by
  have r := rate_pos k
  rw [Finset.sum_range_succ']
  have e : (n.choose 0:ℝ) * sizeFee k P 0 = 2^k := by simp [sizeFee]
  rw [e]
  calc
    _ ≤ (∑ j ∈ Finset.range n, 2^k * labelRate k * n * (1/2:ℝ)^j) + 2^k :=
      add_le_add_left (Finset.sum_le_sum fun j _ => geom_pay n k j hp budget) _
    _ ≤ (2^k * labelRate k * n) * 2 + 2^k * n := by
      rw [←Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (geom_half _) (by positivity))
        (le_mul_of_one_le_right (by positivity) hn)
    _ = _ := by unfold graphFee; ring

theorem cover_mean (F : NewtonBackground) (hn : 1 < (n:ℝ)) (hl : 1 ≤ Real.log n)
    (ha : 0 < A) (k : ℕ) (budget : 2 * labelRate k * boostFee F A ≤ Real.log n) :
    (∫⁻ x, cover (payKernel F hn hl ha) (Fin n) k x ∂iid F (Fin n)) ≤
      ENNReal.ofReal (graphFee k * n) := by
  let P := boostFee F A / (n*Real.log n)
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < Real.log n := by linarith
  obtain ⟨a,b⟩ := pay_nn F ha
  have hp : 0 ≤ P := by unfold P boostFee; positivity
  have z : labelRate k * n * P ≤ 1/2 := by
    unfold P
    field_simp
    linarith
  have t := count_records (Fin n) k hp
  rw [Fintype.card_fin] at t
  have h := t.trans (vertex_series n k hn.le hp z)
  refine (cover_bound (payKernel F hn hl ha) (Fin n) k).trans ?_
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg hp _)]
  apply Finset.sum_congr rfl
  intro p _
  rw [ENNReal.ofReal_pow hp]
  rfl

end
end NewtonI.Start
