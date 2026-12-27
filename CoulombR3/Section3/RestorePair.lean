import CoulombR3.Section3.RestoreInside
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

def slowNorm (B : ExtendedBackground) (C M Y v N : ℝ) :=
  coeffSlow B C * amp v N * (2*M+scale v N * Y)
def slowFee (B : ExtendedBackground) (C M Y v N : ℝ) :=
  M + (2+B.L0)*slowNorm B C M Y v N + B.L0*(C*scale v N)*Y

lemma paired_difference (cur : Curvature B) (fit : duration P Q ≤ B.T)
    (c : 0 ≤ C) (m : 0 ≤ M) (a : 0 ≤ Y)
    (z : Stays P Q j₀ Y) (ne : i₀ ≠ j₀)
    (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (vp : 0 < v) (low : Control T s(i₀,j₀) v C)
    {ℓ : ℝ} (hl : ℓ ∈ common P Q) (zero : dy P Q i₀ j₀ ℓ = 0) (start : dw P Q i₀ j₀ ℓ = 0)
    (hs : s ∈ common P Q) (hu : u ∈ common P Q) :
    ‖resid B P Q i₀ s u‖ ≤ slowFee B C M Y v n := by
  let X := slowNorm B C M Y v n
  have val (r) (hr : r ∈ common P Q) : distE P Q i₀ j₀ r ≤ X := by
    have o : distE P Q i₀ j₀ ℓ = 0 := by simp [distE,zero,start]
    have f := response cur fit c vp ne low hl hr a (show 0 ≤ 2*M by positivity)
      (fun _ h => z.x (uIcc_subset_Icc hl hr h))
      (fun _ hx => difference h h' hl (uIcc_subset_Icc hl hr hx))
    rwa [o,zero_add] at f
  have vx (r) (hr : r ∈ common P Q) : ‖dw P Q i₀ j₀ r‖ ≤ X :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (val r hr)
  have xp := (norm_nonneg _).trans (vx s hs)
  have lp := B.hL0
  let D := B.L0 * (C*scale v n)*Y
  have dp : 0 ≤ D := by unfold D scale; positivity
  have sl : ‖∫ r in s..u, bg B P Q i₀ r - bg B P Q j₀ r‖ ≤ B.L0*X+D := by
    refine le_trans ?_ (mul_le_of_le_one_right (by positivity) (apart (fit.trans B.hT_le_one) hs hu))
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    have ar := uIcc_subset_Icc hs hu (uIoc_subset_uIcc hr)
    rw [split_field]
    apply (norm_add_le ..).trans
    refine add_le_add ?_ (shift_price cur fit ne low ar (z.x ar))
    apply le_trans (inc_lip B r _ _ _)
    rw [← edge_eq]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (norm_nonneg _)).trans (val r ar)) lp
  have x := uIcc_subset_Icc hs hu
  rw [intervalIntegral.integral_sub ((bg_cont T fit i₀).mono x).intervalIntegrable
    ((bg_cont T fit j₀).mono x).intervalIntegrable] at sl

  have q : ‖resid B P Q i₀ s u - resid B P Q j₀ s u‖ ≤ (2+B.L0)*X+D := by
    have eq : resid B P Q i₀ s u - resid B P Q j₀ s u =
        dw P Q i₀ j₀ u - dw P Q i₀ j₀ s -
        ((∫ r in s..u, bg B P Q i₀ r) - ∫ r in s..u, bg B P Q j₀ r) := by
      unfold dw resid; abel
    rw [eq]
    refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
      (add_le_add (vx u hu) (vx s hs))) sl).trans ?_)
    linarith
  have r := h' s hs u hu
  rw [show kick P Q j₀ i₀ = fun r => -kick P Q i₀ j₀ r from funext (fun _ => swap),
    intervalIntegral.integral_neg] at r
  have g := (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add (h s hs u hu) r)) q)
  rw [show ∀ a b c : R3, a-b+(c- -b)+(a-c) = (2:ℝ) • a by
    intro a b c; rw [two_smul]; abel, norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at g
  change _ ≤ M+(2+B.L0)*X+D
  linarith only [g,dp,mul_nonneg (show 0 ≤ 2+B.L0 by positivity) xp]

end
end CoulombR3.Section3.Restoration
