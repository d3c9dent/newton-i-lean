-- Adapted from CoulombR3/Section3/DoubleNear.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoubleDensity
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

def difference (X Z : ℝ → PhasePoint) (t : ℝ) := ‖(X t).1 - (Z t).1‖

structure PairBound (B : Coarse.Kit) (L : RoughSpatialField)
    (X Z : ℝ → PhasePoint) (C p q p' q' r σ : ℝ)
    (t t' : ℝ) (F : PhasePoint → ℝ≥0∞) : Prop where
  size : ∀ z, F z ≤ ENNReal.ofReal (weightPair p q p' q')
  links : PairHit B L {z | F z ≠ 0} X Z C p p' r t t'
  near : ∀ z, F z ≠ 0 → difference X Z t ≤ C*σ*(r+|t-t'|)

lemma wp_nonneg (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p') (hq' : 0 < q') :
    0 ≤ weightPair p q p' q' := by unfold weightPair; positivity

lemma kn (cp : 0 < C) : 0 ≤ kernelFactor C :=
  mul_nonneg (factor_nn cp) (by positivity)

lemma differ_nn (X Z : ℝ → PhasePoint) (t : ℝ) : 0 ≤ difference X Z t := norm_nonneg _

include cp hp hp' hr hq hq' hs mt mt' in
lemma pair_density {F : PhasePoint → ℝ≥0∞} (mF : Measurable F)
    (z : PairBound B data.field X Z C p q p' q' r σ t t' F) :
    ∫⁻ y, F y ≤ ENNReal.ofReal (kernelFactor C/(q*q')) *
      ENNReal.ofReal (((r+difference X Z t/σ+|t-t'|)^3)⁻¹) := by
  let S := {y | F y ≠ 0}
  have m : MeasurableSet S := (measurableSet_eq_fun mF measurable_const).compl
  by_cases ex : S.Nonempty
  · have loc := z.near ex.choose ex.choose_spec
    have cover : ∀ y, F y ≤ S.indicator (fun _ => ENNReal.ofReal (weightPair p q p' q')) y := by
      intro y
      by_cases a : y ∈ S
      · rw [indicator_of_mem a];exact z.size y
      rw [show F y = 0 from not_ne_iff.mp a];exact bot_le
    refine (lintegral_mono cover).trans ?_
    rw [lintegral_indicator m,setLIntegral_const]
    refine (mul_le_mul' le_rfl (fixed_density cp hp hp' hr z.links mt mt' m)).trans ?_
    rw [←ENNReal.ofReal_mul (wp_nonneg hp hq hp' hq'),
      ←ENNReal.ofReal_mul (div_nonneg (kn cp) (by positivity))]
    exact ENNReal.ofReal_le_ofReal
      (absorb_distance cp hp hp' hr hq hq' hs (differ_nn ..) (abs_nonneg _) loc)
  have h : F = 0 := funext (fun y => not_ne_iff.mp (fun m => ex ⟨y,m⟩))
  simp [h]

end
end NewtonI.TwoChords
