-- Adapted from CoulombR3/Section3/DoubleDensity.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoubleVelocity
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

include cp hp hp' hr hit mt mt' in
lemma fixed_density (me : MeasurableSet E) :
    volume E ≤ ENNReal.ofReal
      (volumeFactor C * (p^3*p'^3) * ((max r |t-t'|)^3)⁻¹) := by
  rcases le_total |t-t'| r with u|u
  · rw [max_eq_left u]
    rcases hit.thin with ⟨v,vp,vs,w,h⟩|⟨v,vp,vs,w,h⟩
    · exact (velocity_hit data (by positivity) (by positivity) hit.left h).trans
        (ENNReal.ofReal_le_ofReal (velocity_cost cp hp hp' hr vp vs))
    rw [mul_comm (p^3)]
    exact (velocity_hit data (by positivity) (by positivity) hit.right h).trans
      (ENNReal.ofReal_le_ofReal (velocity_cost cp hp' hp hr vp vs))
  have h := hr.trans_le u
  rw [max_eq_right u]
  refine (double_hit data mt' mt h (mul_pos cp hp').le (mul_pos cp hp).le me
    hit.right hit.left).trans_eq ?_
  unfold content volumeFactor
  congr 1
  rw [div_pow,div_eq_mul_inv];ring

def weightPair (p q p' q' : ℝ) := (p^3*q)⁻¹ * (p'^3*q')⁻¹
def kernelFactor (C : ℝ) := volumeFactor C * (2*(1+C))^3

include cp hp hp' hr hq hq' hs in
lemma absorb_distance {u d : ℝ} (dp : 0 ≤ d) (up : 0 ≤ u)
    (close : d ≤ C * σ * (r + u)) :
    weightPair p q p' q' *
      (volumeFactor C * (p^3*p'^3) * ((max r u)^3)⁻¹) ≤
    kernelFactor C / (q*q') * ((r+d/σ+u)^3)⁻¹ := by
  have vp := hr.trans_le (le_max_left r u)
  have lp : 0 < r+d/σ+u := by positivity
  have h₀ : d/σ ≤ C*(r+u) := (div_le_iff₀ hs).mpr (by linarith)
  have a : r+d/σ+u ≤ 2*(1+C)*max r u := by
    have s := le_max_left r u
    have t := le_max_right r u
    linarith [mul_le_mul_of_nonneg_left s cp.le,mul_le_mul_of_nonneg_left t cp.le]
  have b₁ := pow_le_pow_left₀ lp.le a 3
  rw [mul_pow] at b₁
  have f := factor_nn cp
  unfold weightPair kernelFactor
  generalize r+d/σ+u = m at lp b₁ ⊢
  field_simp
  linarith only [mul_le_mul_of_nonneg_left b₁ f]

end
end NewtonI.TwoChords
