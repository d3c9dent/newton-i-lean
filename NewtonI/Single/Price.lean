import NewtonI.Single.Band

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

open NewtonI.Rough
variable {data : RoughFieldData B.Tbar B.T}
variable (c : Certified B data n)
include c
lemma time_fee : coincident B n ≤ quota n := by
  have u := c.fit.1.toLarge
  have d := u.unit (zero_le_one.trans B.density) c.budget.density
  have v := (u.fixed (a:=257) (by norm_num) (by norm_num)).mul
    (u.unit unitBallVolumeR3_nonneg c.fit.1.ball)
  have k := (d.mul (u.fixed (a:=2) (by norm_num) (by norm_num))).mul
    (v.mul ((u.unit B.radius.le c.budget.radius).pow 2))
  rw [coincident,← ENNReal.ofReal_mul d.nonneg,← ENNReal.ofReal_mul
    (mul_nonneg d.nonneg (mul_nonneg (by norm_num) u.dp.le))]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (small_pay u.pos.le k (by decide)))
  ring

lemma hit_fee : hitCost B n ≤ quota n := by
  have u := c.fit.1.toLarge
  have d := u.unit (zero_le_one.trans B.density) c.budget.density
  have v := (u.fixed (a:=257) (by norm_num) (by norm_num)).mul
    (u.unit unitBallVolumeR3_nonneg c.fit.1.ball)
  have f := u.unit B.pos.le c.budget.budget
  have p₀ := B.zero.2
  have q₀ := B.early.le
  have t := u.unit (add_nonneg p₀ q₀) (by simpa using c.fit.1.span)
  have two := u.fixed (a:=2) (by norm_num) (by norm_num)
  have w := two.add (two.mul f)
  have w₁ := w.mul (u.fixed (a:=((14:ℝ)/15)⁻¹) (by norm_num) (by norm_num))
  have w₂ := w.mul (u.fixed (a:=((1:ℝ)/3)⁻¹) (by norm_num) (by norm_num))
  rw [←div_eq_mul_inv] at w₁ w₂
  have a := (u.fixed (a:=8) (by norm_num) (by norm_num)).mul v
  have k := (d.mul t).mul (((a.mul (w₁.pow 2)).add (a.mul (w₂.pow 2))).mul f)
  have δ := u.dp
  have b : B.C * brush n / spanN n ≤ B.C * roughDelta n := by
    rw [spanN,div_le_iff₀ (pow_pos δ 60),mul_assoc,brush,
      show (150:ℝ) = ((150:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      ←pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one δ.le u.ds (by decide)) B.pos.le
  rw [hitCost,roughOrdinaryPrice,←mul_add,←ENNReal.ofReal_mul d.nonneg,
    ←ENNReal.ofReal_add,←ENNReal.ofReal_mul (d.mul t).nonneg,←add_mul]
  · refine ENNReal.ofReal_le_ofReal (le_trans ?_ (small_pay u.pos.le k (by decide)))
    rw [mul_assoc _ _ (roughDelta n),mul_assoc _ B.C]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left b ((a.mul (w₁.pow 2)).add (a.mul (w₂.pow 2))).nonneg)
      (d.mul t).nonneg
  · exact mul_nonneg (a.mul (w₁.pow 2)).nonneg (div_nonneg (tolerance c).1.le (pow_nonneg δ.le 60))
  · exact mul_nonneg (a.mul (w₂.pow 2)).nonneg (div_nonneg (tolerance c).1.le (pow_nonneg δ.le 60))

end
end NewtonI.Coarse.Single

