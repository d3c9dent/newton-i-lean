import CoulombR3.Section3.ResidenceReady
import CoulombR3.Section3.ResidenceCompare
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

structure Hinge (B : ExtendedBackground) (U : Pins.Calibration) (e : LocalEdge P) : Prop where
  isolated : Isolated U B e
  narrow : U.angle B e ≤ P.N^(-(2*iota₀))

include ok h

lemma Room.light_eq (t : ordinary B A μ e) : equivalent P e.left e.right := by
  have a := ok.light
  rw [← (physical h.pr.first).size] at a
  exact equivalent_of_far (h.sep e 0 h.start) (h.pq e)
    (far P.hN a (ok.beginning h t) (h.lower e.left e.right e.property.2.2 _ h.start))

lemma Room.heavy_eq (w : Hinge B U e) : equivalent P e.left e.right := by
  obtain ⟨F,u⟩ := h.fits _ w.isolated
  have x := w.narrow
  rw [measure_angle u] at x
  have a := ok.high
  rw [← (physical h.pr.first).size] at a
  exact equivalent_of_far (h.sep e 0 h.start) (h.pq e)
    (far_angle P.hN F.p_pos (h.pq e) a x ((U.peak_fits u).2.2.2.2.2.2 _ h.start))

lemma Room.small_angle (w : Hinge B U e) :
    Section3.weight B A e ≤ P.N^(1-3*iota₀)*e.initialScale^2 := by
  obtain ⟨F,u⟩ := h.fits _ w.isolated
  have a := ok.logH
  rw [←(physical h.pr.first).size] at a
  have m : 0 ≤ U.angle B e := by rw [measure_angle u]; positivity [F.p_pos,P.hN]
  refine (h.upper u).trans ((mul_le_mul a
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m w.narrow 2)
      (by positivity [P.hN] : 0 ≤ P.N*e.initialScale^2))
    (by positivity [P.hN]) (by positivity [P.hN])).trans ?_)
  have g : P.N^(iota₀/2)*(P.N*(P.N^(-(2*iota₀)))^2) ≤ P.N^(1-3*iota₀) := by
    rw [←Real.rpow_mul_natCast P.hN.le,mul_comm P.N,←Real.rpow_add_one P.hN.ne',
      ←Real.rpow_add P.hN]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [h.hn]) (by norm_num [iota₀])
  rw [mul_right_comm P.N,←mul_assoc]
  exact mul_le_mul_of_nonneg_right g (sq_nonneg _)

omit ok in
lemma Facts.triangle (ij : i ≠ j) (zk : j ≠ z) (c : equivalent P i z) :
    P.qScale i z 0 ≤ 4*rawC B r*P.qScale i j 0 ∨
      P.qScale i z 0 ≤ 4*rawC B r*P.qScale j z 0 := by
  have a := h.raw_le ij h.start
  have b := h.raw_le zk h.start
  have d := norm_sub_le_norm_sub_add_norm_sub (P.x i 0) (P.x j 0) (P.x z 0)
  have f := norm_sub_le_norm_sub_add_norm_sub (P.v i 0) (P.v j 0) (P.v z 0)
  unfold equivalent GroupSystem.r GroupSystem.vRel at c
  unfold GroupSystem.r GroupSystem.vRel at a b
  by_contra! t
  linarith only [a,b,d,f,c,t.1,t.2]

end Residence

end
end CoulombR3.Section3.TwoChords
