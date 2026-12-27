import NewtonI.Transport.Encoding
import NewtonI.Transport.Discrepancy

/-! For a Lipschitz test on the encoded space each increment factors
through its finite code. This gives the dual bound without choosing
an optimal assignment of the labels. -/
open Set Function MeasureTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.Transport
open Concentration
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192

variable {J k n : ℕ} {φ : Space J → ℝ} {R : ℝ}
    (μ : Measure PhasePoint) [IsProbabilityMeasure μ]
    (x : Fin n → PhasePoint)

def bias (f : PhasePoint → ℝ) := avg f x - ∫ y, f y ∂μ
omit [IsProbabilityMeasure μ] in
lemma bias_sub {f g : PhasePoint → ℝ} (h : Integrable f μ) (h' : Integrable g μ) :
    bias μ x (fun y => f y-g y) = bias μ x f - bias μ x g := by
  simp only [bias,avg,Finset.sum_sub_distrib,sub_div,integral_sub h h']; ring

def test (R : ℝ) (φ : Space J → ℝ) (k : ℕ) := φ ∘ front R J k
def increment (φ : Space J → ℝ) (k : ℕ) (c : Code (k+1)) :=
  φ (draw J c) - φ (draw J (restrictCode c))

lemma test_step (R : ℝ) (φ : Space J → ℝ) (k : ℕ) :
    (fun y => test R φ (k+1) y - test R φ k y) = increment φ k ∘ code R (k+1) := by
  rfl
lemma test_int (R : ℝ) (hφ : LipschitzWith 1 φ) (k : ℕ) : Integrable (test R φ k) μ := by
  apply Integrable.of_bound (hφ.continuous.measurable.comp (front_meas R J k)).aestronglyMeasurable
    (1+‖φ 0‖)
  apply ae_of_all
  intro y
  apply (norm_le_norm_sub_add _ (φ 0)).trans
  apply add_le_add_left
  rw [← dist_eq_norm]
  apply (hφ.dist_le_mul _ _).trans
  rw [dist_zero_right]
  simpa [front] using (draw_bound (J:=J) (code R k y))

lemma increment_bound (hφ : LipschitzWith 1 φ) (c : Code (k+1)) :
    |increment φ k c| ≤ w k := by
  rw [increment, ← Real.dist_eq]
  apply (hφ.dist_le_mul _ _).trans
  simpa using (draw_step (J:=J) c)

theorem test_bias (hn : 0 < n) (R : ℝ) (hφ : LipschitzWith 1 φ) (k : ℕ) :
    |bias μ x (test R φ k)| ≤ Z μ R k x := by
  induction k with
  | zero =>
    have h : test R φ 0 = fun _ => φ 0 := by ext; simp [test,front_zero]
    have hp : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [h]
    simp [bias,Z,avg,hp]
  | succ k ih =>
    have hh := pairing μ _ (code_meas R (k+1)) (increment_bound hφ (k:=k)) x
    change |bias μ x (increment φ k ∘ code R (k+1))| ≤ _ at hh
    rw [← test_step,bias_sub μ x (test_int μ R hφ _) (test_int μ R hφ _)] at hh
    have h₁ := abs_sub_le (bias μ x (test R φ (k+1))) (bias μ x (test R φ k)) 0
    rw [sub_zero,sub_zero] at h₁
    rw [Z,Finset.sum_range_succ,add_comm (G:=ℝ)]
    exact h₁.trans (add_le_add hh ih)

end
end NewtonI.Transport
