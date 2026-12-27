import CoulombR3.Section3.RestoreControl
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

variable {x w₀ f : ℝ → R3} {b₁ : ℝ → ℝ} {s t₀ z : ℝ}

def multiplier (C : ℝ) := (2+C)*Real.exp (2*C)

lemma arc_response
    (len : |t₀-s| ≤ 1) (c : 0 ≤ C) (y : 0 ≤ Y)
    (i : IntervalIntegrable w₀ volume s t₀) (j : IntervalIntegrable f volume s t₀)
    (l : IntervalIntegrable b₁ volume s t₀) (m : ∀ r ∈ uIcc s t₀, 0 ≤ b₁ r)
    (wx : ∀ u ∈ uIcc s t₀, ∀ v ∈ uIcc s t₀, x v - x u = ∫ r in u..v, w₀ r)
    (force : ∀ v ∈ uIcc s t₀, ‖f v‖ ≤ b₁ v * ‖x v‖)
    (rest : ∀ v ∈ uIcc s t₀, ‖w₀ v - w₀ s - ∫ r in s..v, f r‖ ≤ Y)
    (mass : (∫ v in uIcc s t₀, b₁ v) ≤ M)
    (mom : (∫ v in uIcc s t₀, |v-z| * b₁ v) ≤ C) :
    ‖x t₀‖ + ‖w₀ t₀‖ ≤ (1+2*multiplier C*(1+M))*(‖x s‖+‖w₀ s‖+Y) := by
  let g := fun v => w₀ v - w₀ s - ∫ r in s..v, f r
  have wv (v) : w₀ v = w₀ s + (g v - g s) + ∫ r in s..v, f r := by
    unfold g; simp; abel
  have e (v) (hv : v ∈ uIcc s t₀) : ‖w₀ s‖ + ‖g v - g s‖ ≤ ‖w₀ s‖+Y := by
    simpa [g] using rest v hv
  let R := multiplier C*(1+M)*(‖w₀ s‖+Y+‖x s‖)
  have bd (v) (hv : v ∈ uIcc s t₀) : ‖w₀ v‖ ≤ R := by
    have y' := add_nonneg (norm_nonneg (w₀ s)) y
    have h' : multiplier C*(1+∫ v in uIcc s t₀, b₁ v)*(‖w₀ s‖+Y+‖x s‖) ≤ R := by
      have p : 0 ≤ multiplier C := by unfold multiplier; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by gcongr) p) (by positivity)
    apply le_trans _ h'
    unfold multiplier
    rcases le_total s t₀ with d|d
    · rw [uIcc_of_le d] at m wx force e mom hv ⊢
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le d]
      have a := (first_moment_estimate_forward d ((le_abs_self _).trans len) c y'
        i j l m wx (fun u _ => wv u) force e).2 z
        (by rwa [intervalIntegral.integral_of_le d,← integral_Icc_eq_integral_Ioc])
      exact a.1 v hv
    rw [uIcc_of_ge d] at m wx force e mom hv ⊢
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le d]
    rw [abs_sub_comm] at len
    have a := (first_moment_estimate_backward d ((le_abs_self _).trans len) c y'
      i.symm j.symm l.symm m wx (fun u _ => wv u) force e).2 z
      (by rwa [intervalIntegral.integral_of_le d,← integral_Icc_eq_integral_Ioc])
    exact a.1 v hv
  have d : ‖x t₀-x s‖ ≤ R * |t₀-s| := by
    rw [wx s left_mem_uIcc t₀ right_mem_uIcc]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv => bd v (uIoc_subset_uIcc hv))
  have h := bd t₀ right_mem_uIcc
  have p := (norm_nonneg _).trans h
  have q := d.trans (mul_le_of_le_one_right p len)
  unfold R at q h
  linarith only [q,h,norm_le_norm_sub_add (x t₀) (x s),y,norm_nonneg (w₀ s)]

end
end CoulombR3.Section3.Restoration
