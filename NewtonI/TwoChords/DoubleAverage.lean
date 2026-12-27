-- Adapted from CoulombR3/Section3/DoubleAverage.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoubleNear
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {i j k n l : ℕ}
    {x y z u v : V} {s t a b c p q r d g h w C R K T N M Q W : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {f : ℝ → ℝ → PhasePoint → ℝ≥0∞}
    {p' q' t' x₁ x₂ y₁ y₂ : ℝ} {L₀ : ℝ≥0∞}

variable {m σ τ ξ δ β γ : ℝ} {E : Set PhasePoint}
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)

variable (cp : 0 < C) (hp : 0 < p) (hp' : 0 < p') (hr : 0 < r)
    (hq : 0 < q) (hq' : 0 < q') (hs : 0 < σ) (hb : 0 < b)
    (hit : PairHit B data.field E X Z C p p' r t t')
    (mt : t ∈ B.interval) (mt' : t' ∈ B.interval)

variable (big : r*σ ≤ δ) (fee : b*δ ≤ γ*(q*q'*r^2)) (gp : 0 ≤ γ)
    (mj : MeasurableSet J) (sub : J ⊆ B.interval)
    (mf : ∀ t t', Measurable (f t t'))
    (bd : ∀ t ∈ J, ∀ t' ∈ J, PairBound B data.field X Z C p q p' q' r σ t t' (f t t'))

include hr hq hq' hs hb big fee gp in
lemma enlarge (d₀ : 0 ≤ d) :
    1/(q*q') * ((r+d/σ)^2)⁻¹ ≤ γ * (δ/b) * ((δ+d)^2)⁻¹ := by
  have dp := (mul_pos hr hs).trans_le big
  have hg : r*(δ+d) ≤ δ*(r+d/σ) := by
    have h : r*d ≤ δ*(d/σ) := by
      rw [←mul_div_assoc,le_div_iff₀ hs]
      linarith only [mul_le_mul_of_nonneg_right big d₀]
    linarith
  have ht := pow_le_pow_left₀ (by positivity) hg 2
  rw [mul_pow,mul_pow] at ht
  have ha : 0 < r+d/σ := by positivity
  generalize r+d/σ = a at ht ha ⊢
  have hu := mul_le_mul_of_nonneg_left ht hb.le
  have hp₀ := mul_le_mul_of_nonneg_right fee (show 0 ≤ δ*a^2 by positivity)
  have hx : r^2 * (b * (δ+d)^2) ≤ r^2 * (γ * δ * (q*q') * a^2) := by
    linarith only [hu,hp₀]
  have v := le_of_mul_le_mul_left hx (sq_pos_of_pos hr)
  field_simp
  linarith only [v]

end
end NewtonI.TwoChords
