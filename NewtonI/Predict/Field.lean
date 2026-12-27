import NewtonI.Predict.Core

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}


abbrev Aug := ℝ × PhasePoint

def field (m ρ : ℝ) (_ : ℝ) (z : Aug) : Aug :=
  (0,z.2.2, (2*m) • core (max z.1 ρ) z.2.1)

def lip (m ρ : ℝ) := 1 + (2*m)*(3/ρ^3+2/ρ^3)
lemma lip_nn (h : 0 ≤ m) (p : 0 < ρ) : 0 ≤ lip m ρ := by unfold lip; positivity
lemma change_x (hp : 0 < ρ) (hr : ρ ≤ R) (x y : R3) :
    ‖core R x-core R y‖ ≤ 2/ρ^3 * ‖x-y‖ := by
  have h := hp.trans_le hr
  rw [core_eq h,core_eq h]
  exact (Binary.cut_lip h x y).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hp.le hr 3))
    (norm_nonneg _))

lemma core_lip (hp : 0 < ρ) (z w : Aug) :
    ‖core (max z.1 ρ) z.2.1 - core (max w.1 ρ) w.2.1‖ ≤ (3/ρ^3+2/ρ^3)*‖z-w‖ := by
  rw [add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (core (max w.1 ρ) z.2.1) _).trans
  have v : |z.1-w.1| ≤ ‖z-w‖ := norm_fst_le (z-w)
  have e : ‖z.2.1-w.2.1‖ ≤ ‖z-w‖ :=
    (norm_fst_le (z-w).2).trans (norm_snd_le _)
  exact add_le_add
    ((change_radius hp (le_max_right _ _) (le_max_right _ _) _).trans
      (mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans v) (by positivity)))
    ((change_x hp (le_max_right _ _) _ _).trans (mul_le_mul_of_nonneg_left e (by positivity)))

lemma field_lip (h : 0 ≤ m) (p : 0 < ρ) (t : ℝ) (z w : Aug) :
    ‖field m ρ t z - field m ρ t w‖ ≤ lip m ρ * ‖z-w‖ := by
  have a := lip_nn h p
  have hl : 1 ≤ lip m ρ := by unfold lip; exact le_add_of_nonneg_right (by positivity)
  rw [Prod.norm_def,Prod.snd_sub,Prod.norm_def]
  refine max_le (by simp [field,mul_nonneg a (norm_nonneg (z-w))]) (max_le ?_ ?_)
  · exact ((norm_snd_le (z-w).2).trans (norm_snd_le _)).trans
      (le_mul_of_one_le_left (norm_nonneg _) hl)
  simp only [Prod.snd_sub, field,←smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*m)]
  exact (mul_le_mul_of_nonneg_left (core_lip p z w) (by positivity : 0 ≤ 2*m)).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

lemma field_cont (h : 0 ≤ m) (p : 0 < ρ) (t : ℝ) : Continuous (field m ρ t) := by
  have v : LipschitzWith ⟨_,lip_nn h p⟩ (field m ρ t) := LipschitzWith.of_dist_le_mul
    (fun x y => by rw [dist_eq_norm,dist_eq_norm]; exact field_lip h p t x y)
  exact v.continuous

end
end NewtonI.Predict

