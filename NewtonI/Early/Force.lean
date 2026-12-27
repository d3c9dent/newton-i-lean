import NewtonI.Binary.Proposition

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Early
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Binary
variable {x y : Two}

def shift (x y : Two) := positions x - positions y
def gap (x : Two) := ‖diff x 0 1‖

lemma gap_eq (x : Two) (i : Fin 2) : ‖diff x i (partner i)‖ = gap x := by
  fin_cases i
  · rfl
  exact norm_sub_rev (x 1).1 (x 0).1

lemma gap_error (x y : Two) (i : Fin 2) :
    ‖diff x i (partner i) - diff y i (partner i)‖ ≤ 2*‖shift x y‖ := by
  have e : diff x i (partner i) - diff y i (partner i) = shift x y i - shift x y (partner i) := by
    change ((x i).1 - (x (partner i)).1) - ((y i).1 - (y (partner i)).1) =
      ((x i).1 - (y i).1) - ((x (partner i)).1 - (y (partner i)).1)
    abel
  rw [e,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))

lemma gap_close (x y : Two) : |gap x - gap y| ≤ 2*‖shift x y‖ :=
  (abs_norm_sub_norm_le _ _).trans (gap_error x y 0)

def accel (I : NewtonBackground) (n : ℕ) (t : ℝ) (x : Two) :=
  fun i : Fin 2 => (n:ℝ)⁻¹ • gravity (diff x i (partner i)) + I.E t (x i).1

lemma gravity_close (hp : 0 < gap x) (hy : gap x / 2 ≤ gap y) (i : Fin 2) :
    ‖gravity (diff x i (partner i)) - gravity (diff y i (partner i))‖ ≤
      (32*(gap x ^ 3)⁻¹)*‖shift x y‖ := by
  have p := half_pos hp
  have a : gap x/2 ≤ ‖diff x i (partner i)‖ := by rw [gap_eq]; linarith
  have b : gap x/2 ≤ ‖diff y i (partner i)‖ := by rw [gap_eq]; exact hy
  rw [← cut_exact p a,← cut_exact p b]
  apply (cut_lip p _ _).trans
  apply (mul_le_mul_of_nonneg_left (gap_error x y i) (by positivity : 0 ≤ 2/(gap x/2)^3)).trans_eq
  field_simp
  ring

theorem accel_close (I : NewtonBackground) (n : ℕ) (t : ℝ)
    (hp : 0 < gap x) (hy : gap x/2 ≤ gap y) :
    ‖accel I n t x - accel I n t y‖ ≤
      (I.L0 + 32*((n:ℝ)⁻¹*(gap x ^ 3)⁻¹))*‖shift x y‖ := by
  have hl := I.hL0
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply,accel,add_sub_add_comm,← smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  have e : ‖I.E t (x i).1 - I.E t (y i).1‖ ≤ I.L0 * ‖shift x y‖ :=
    (I.hE_lip_global t _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (shift x y) i) hl)
  apply (add_le_add (mul_le_mul_of_nonneg_left (gravity_close hp hy i)
    (by positivity : 0 ≤ (n:ℝ)⁻¹)) e).trans_eq
  ring
end
end NewtonI.Early

