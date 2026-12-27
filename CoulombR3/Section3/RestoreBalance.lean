import CoulombR3.Section3.RestoreSlow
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

variable {i₀ j₀ l : Fin n} {s t₀ u : ℝ}

def Stays (P Q : GroupSystem n) (i : Fin n) (Y : ℝ) :=
  ∀ u ∈ common P Q, err P Q i u ≤ Y

lemma Stays.x (h : Stays P Q i₀ Y) (hu : u ∈ common P Q) : ‖dx P Q i₀ u‖ ≤ Y :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (h u hu)
lemma Stays.vel (h : Stays P Q i₀ Y) (hu : u ∈ common P Q) : ‖dv P Q i₀ u‖ ≤ Y :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (h u hu)
lemma Stays.pin (T : Twin P Q) (y : Stays P Q i₀ Y) (z : Stays P Q j₀ Y)
    (hs : s ∈ common P Q) (eq : dy P Q i₀ j₀ s = 0) (hu : u ∈ common P Q) :
    ‖dy P Q i₀ j₀ u‖ ≤ 2*Y*|u-s| := by
  refine arc_position (move_pair T _ _ hs hu) eq ?_
  intro r hr _
  have a := uIcc_subset_Icc hs hu (uIoc_subset_uIcc hr)
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add (y.vel a) (z.vel a))

def isolated (B : ExtendedBackground) (P Q : GroupSystem n) (i j : Fin n) (M : ℝ) :=
  ∀ s ∈ common P Q, ∀ u ∈ common P Q,
    ‖resid B P Q i s u - ∫ r in s..u, kick P Q i j r‖ ≤ M

lemma difference (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (hs : s ∈ common P Q) (hu : u ∈ common P Q) :
    ‖excess B P Q i₀ j₀ s u‖ ≤ 2*M := by
  have t := h' s hs u hu
  rw [show kick P Q j₀ i₀ = fun r => -kick P Q i₀ j₀ r from funext (fun _ => swap),
    intervalIntegral.integral_neg] at t
  have a := (norm_sub_le ..).trans (add_le_add (h s hs u hu) t)
  rw [two_mul]
  unfold excess
  rw [two_smul]
  convert a using 2
  abel

lemma drop_field (B : ExtendedBackground) (y : Stays P Q i₀ Y)
    (hs : s ∈ common P Q) (hu : u ∈ common P Q) :
    ‖∫ r in s..u, bg B P Q i₀ r‖ ≤ B.L0*Y*|u-s| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr =>
    (B.hE_lip_global r _ _).trans (mul_le_mul_of_nonneg_left
      (y.x (uIcc_subset_Icc hs hu (uIoc_subset_uIcc hr))) B.hL0))

lemma bare (y : Stays P Q i₀ Y) (z : Stays P Q j₀ Y)
    (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (hs : s ∈ common P Q) (hu : u ∈ common P Q) (start : dw P Q i₀ j₀ s = 0) :
    ‖dw P Q i₀ j₀ u - ∫ r in s..u, (2:ℝ) • kick P Q i₀ j₀ r‖ ≤
      2*M+2*(B.L0*Y)*|u-s| := by
  have e : dw P Q i₀ j₀ u - (∫ r in s..u, (2:ℝ) • kick P Q i₀ j₀ r) =
      excess B P Q i₀ j₀ s u + ((∫ r in s..u, bg B P Q i₀ r) - ∫ r in s..u, bg B P Q j₀ r) := by
    rw [← sub_zero (dw P Q i₀ j₀ u),← start,intervalIntegral.integral_smul]
    unfold excess resid dw
    abel
  rw [e,mul_assoc 2 (B.L0*Y),two_mul (B.L0*Y*|u-s|)]
  exact (norm_add_le ..).trans (add_le_add (difference h h' hs hu)
    ((norm_sub_le ..).trans (add_le_add (drop_field B y hs hu) (drop_field B z hs hu))))

end
end CoulombR3.Section3.Restoration
