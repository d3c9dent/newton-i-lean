import NewtonI.Outside.Pay

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {i j v : V} {e f : Sym2 V} {n m l d : ℕ}
variable {s t L Y : ℝ} {k : Kernel V} {X Z : Signal V}

abbrev cost (P : Bill V) := credit P (Fin.elim0 : Edges V 0)

lemma cost_add (P Q : Bill V) :
    cost (fun l E => P l E + Q l E) = cost P + cost Q := by
  unfold cost
  simp only [total,Finset.sum_add_distrib,mul_add,tsum_add]

lemma cost_mul (x : ℝ≥0∞) (P : Bill V) :
    cost (fun l E => x * P l E) = x * cost P := by
  unfold cost
  simp only [total,← Finset.mul_sum]
  simp_rw [mul_left_comm _ x,ENNReal.tsum_mul_left]

lemma cost_zero : cost (fun _ _ => (0:ℝ≥0∞) : Bill V) = 0 := by
  rw [cost,total]; simp

lemma cost_sum {I : Type} (S : Finset I) (f : I → Bill V) :
    cost (fun l E => ∑ i ∈ S, f i l E) = ∑ i ∈ S, cost (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using cost_zero (V:=V)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,cost_add,ih]

namespace Scheme
variable (A : Scheme V)

def priced (H : Support V) (R m : ℕ) (k : Kernel V) (s : ℝ) :=
  A.gain^(2*R+A.r.M) *
    Words.value (realPart H A.B) H A.r.reg A.B R A.r.M m k s

lemma cost_bound (H : Support V) (R m : ℕ) (k : Kernel V) (s : ℝ) :
    cost (A.unitPrice H R m k s) ≤ A.priced H R m k s := by
  rw [cost,total,priced,Words.value,Words.series,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro l
  have hq : (Finset.univ.filter fun E => E ∈ A.lists H R m l) = A.lists H R m l := by ext; simp
  simp only [unitPrice,← Finset.sum_filter,hq,← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_right (mul_le_mul_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 2) (Nat.le_succ l)) _) _

def supportBill (ret : Bool) (R : ℕ) (k : Kernel V) (s : ℝ) (y : ℝ≥0∞) (H : Support V) :=
  y * A.priced H R (A.penalty ret H) k s +
    if A.limited ret H then 0 else A.priced H R (A.minimum ret H) k s

lemma whole_cost (ret : Bool) (R : ℕ) (k : Kernel V) (s : ℝ) (y : ℝ≥0∞) :
    cost (A.quote ret R k s y) ≤ ∑ H ∈ A.takes ret R, A.supportBill ret R k s y H := by
  unfold quote
  rw [cost_sum _ (A.feeFor ret R k s y)]
  refine Finset.sum_le_sum fun H _ => ?_
  unfold feeFor
  by_cases ha : A.limited ret H
  · simp only [supportBill,ite_eq_left ha,add_zero,cost_mul]
    exact mul_le_mul_right (A.cost_bound _ _ _ _ _) _
  simp only [supportBill,ite_eq_right ha,cost_add,cost_mul]
  exact add_le_add (mul_le_mul_right (A.cost_bound _ _ _ _ _) _) (A.cost_bound _ _ _ _ _)

end Scheme

end
end NewtonI.Outside
