import CoulombR3.Section3.ResidenceAngle
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

open Spread
variable {bM κ : ℝ} {f g : LocalEdge P}

variable {F : PulseProfile P e.left e.right}

open Anchor
variable (ok : Room r B U A μ n) (h : Facts r B U A P)

lemma margin (B : ExtendedBackground) (r : Coordinates.Range) :
    ∀ᶠ n : ℕ in atTop, (4*rawC B r)^2 * (n:ℝ)^(1-3*iota₀) ≤ (n:ℝ)^(1-iota₀/2) := by
  filter_upwards [negligible (c:=(4*rawC B r)^2)
    (show 1-3*iota₀ < 1-iota₀/2 by norm_num [iota₀]) one_pos] with n a
  rwa [one_mul] at a

def FirstRange (B : ExtendedBackground) (A : ℝ) (g : LocalEdge P) :=
  Section3.weight B A g ≤ P.N^(1/2-iota₀)

def Fast (r : Coordinates.Range) (B : ExtendedBackground) (e g : LocalEdge P) :=
  g.initialScale ≤ 4*rawC B r*e.initialScale

lemma factor_lower (pn : 0 < N) (l : base μ N ≤ q^2) :
    N^(1/2-iota₀/2-μ) ≤ N^(1-iota₀/2)*q^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left l (Real.rpow_pos_of_pos pn _).le)
  unfold base
  rw [←Real.rpow_add pn]
  exact le_of_eq (by congr 1; ring)

include ok h
lemma Room.other (t : ordinary B A μ e) (ls : μ ≤ mu₀) (u : ordinary B A μ f) :
    Section3.weight B A f ≤ P.N^(1-iota₀/2)*e.initialScale^2 :=
  u.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith [h.hn] : 1 ≤ P.N)
    (show μ ≤ 1/2-iota₀/2-μ by norm_num [mu₀,iota₀] at *;linarith)).trans
      (factor_lower P.hN (ok.speed h t)))

lemma Room.first (t : ordinary B A μ e) (m : μ = mu₁) (u : FirstRange B A f) :
    Section3.weight B A f ≤ P.N^(1-iota₀/2)*e.initialScale^2 :=
  u.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith [h.hn] : 1 ≤ P.N)
    (show 1/2-iota₀ ≤ 1/2-iota₀/2-μ by rw [m];norm_num [mu₁,iota₀])).trans
      (factor_lower P.hN (ok.speed h t)))

lemma Room.fast (u : Hinge B U f)
    (cut : (4*rawC B r)^2 * (n:ℝ)^(1-3*iota₀) ≤ (n:ℝ)^(1-iota₀/2)) (le : Fast r B e f) :
    Section3.weight B A f ≤ P.N^(1-iota₀/2)*e.initialScale^2 := by
  rw [←(physical h.pr.first).size] at cut
  refine (ok.small_angle h u).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (h.pq f).le le 2) (Real.rpow_pos_of_pos P.hN _).le).trans ?_)
  rw [mul_pow,←mul_assoc,mul_comm (P.N^_)]
  exact mul_le_mul_of_nonneg_right cut (sq_nonneg _)

end Residence

end
end CoulombR3.Section3.TwoChords
