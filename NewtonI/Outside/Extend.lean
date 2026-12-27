import NewtonI.Outside.Limit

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

section Integral
variable (s : ℝ) (E : Edges V (l+1))
variable (mk : ∀ e, Measurable (k e))
omit [Fintype V]

include mk in
lemma weighted_le {f : ℝ → ℝ≥0∞} {y : ℝ≥0∞} (h : ∀ t ∈ Icc (0:ℝ) s, f t ≤ y) :
    weighted k s E f ≤ y * edgeWordWeight k s E := by
  change weighted k s E f ≤ y * ∫⁻ t in orderedSimplex s (l+1), productAt k E t
  rw [mul_comm,← lintegral_mul_const _ (productAt_meas k mk E)]
  exact setLIntegral_mono' (orderedSimplex_measurableSet ..)
    fun _ ht => mul_le_mul_right (h _ (ht.1 0)) _

include mk in
lemma weighted_mul (a : ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hm : Measurable f) :
    weighted k s E (fun t => a * f t) = a * weighted k s E f := by
  have hi : Measurable (fun t => productAt k E t * f (t 0)) :=
    (productAt_meas k mk E).mul (hm.comp (measurable_pi_apply 0))
  rw [weighted,weighted,← lintegral_const_mul _ hi]
  exact lintegral_congr fun _ => mul_left_comm _ _ _

include mk in
lemma weighted_sum {I : Type} (r : Finset I) {f : I → ℝ → ℝ≥0∞} (hm : ∀ i, Measurable (f i)) :
    weighted k s E (fun t => ∑ i ∈ r, f i t) = ∑ i ∈ r, weighted k s E (f i) := by
  simp only [weighted,Finset.mul_sum]
  exact lintegral_finsetSum r (f:=fun i t => productAt k E t * f i (t 0))
    (fun i _ => (productAt_meas k mk E).mul ((hm i).comp (measurable_pi_apply 0)))

end Integral

namespace Network
variable (A : Network V)
lemma extend (mk : ∀ e, Measurable (k e)) (mx : ∀ i, Measurable (X i)) (s : ℝ)
    (E : Edges V (l+1)) (i : V) :
    weighted k s E (A.advance k X i) =
      A.pay i * ∑ e, ∑ j ∈ A.next i e, weighted k s (Fin.cons e E : Edges V (l+2)) (X j) := by
  have hm (e) : Measurable (fun t => ∑ j ∈ A.next i e, oneStep k X e j t) :=
    Finset.measurable_fun_sum _ fun j _ => step_meas mk mx e j
  unfold advance
  rw [weighted_mul s E mk _ (Finset.measurable_fun_sum _ (fun e _ => hm e)),
    weighted_sum s E mk _ hm]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [weighted_sum s E mk _ (step_meas mk mx e)]
  exact Finset.sum_congr rfl (fun j _ => (weighted_step k mk s E e (X j) (mx j)).symm)

end Network

end
end NewtonI.Outside
