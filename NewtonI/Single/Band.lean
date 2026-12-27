import NewtonI.Single.Sum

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

def spanN (N : ℝ) := roughDelta N ^ (60:ℕ)
def allowance₁ (N : ℝ) := Rough.cap N ^ (100:ℕ) * roughDelta N
def quota (N : ℝ) := ENNReal.ofReal (allowance₁ N)
def hitCost (B : Kit) (N : ℝ) := roughOrdinaryPrice (ENNReal.ofReal B.D)
  B.T B.Tbar B.C (B.C*brush N) (spanN N)
def coincident (B : Kit) (N : ℝ) :=
  ENNReal.ofReal B.D * ENNReal.ofReal (2*roughDelta N) *
      ENNReal.ofReal (257 * unitBallVolumeR3 * B.R ^ 2)

variable {data : RoughFieldData B.Tbar B.T} {N u : ℝ}
variable (c : Certified B data n)

lemma small_pay (hN : 0 ≤ N) {u : ℝ} {k : ℕ} (a : Cost (Rough.cap N) k u) (kk : k ≤ 100) :
    u*roughDelta N ≤ allowance₁ N :=
  mul_le_mul_of_nonneg_right (a.up kk).bound (Real.rpow_nonneg hN _)

lemma quota_pay (h : Large N (Rough.cap N)) :
    16 * quota N ≤ ENNReal.ofReal (N^(-Rough.double*(1:ℕ))) := by
  have f := (h.fixed (a:=16) (by norm_num) (by norm_num)).mul ((h.unit h.xp.le le_rfl).pow 100)
  have v := (h.price f (by decide)).trans (by simpa only [Nat.cast_one] using h.groups 1)
  rw [quota,allowance₁,show (16:ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),←mul_assoc]
  exact ENNReal.ofReal_le_ofReal v

include c in
lemma tolerance : 0 < B.C*brush n ∧ B.C*brush n ≤ spanN n := by
  have u₀ := c.fit.1.toLarge
  have bd := u₀.tiny (u₀.unit B.pos.le c.budget.budget) (by decide)
  have h := u₀.dp
  rw [brush,show (150:ℝ) = ((150:ℕ):ℝ) by norm_num,Real.rpow_natCast,spanN]
  refine ⟨mul_pos B.pos (pow_pos h _),?_⟩
  rw [show (150:ℕ) = 1+149 by decide,pow_add,pow_one,←mul_assoc]
  exact (mul_le_of_le_one_left (pow_nonneg h.le _) (bd.le.trans (by norm_num))).trans
    (pow_le_pow_of_le_one h.le u₀.ds (by decide))

lemma span_short (h : Large N u) : spanN N ≤ roughDelta N ^ (3:ℕ) :=
  pow_le_pow_of_le_one h.dp.le h.ds (by decide)

include c in
lemma successor_clock {a t m : ℝ} (sep : roughDelta n ≤ |m-a|) (near : |t-m| ≤ spanN n) :
    spanN n ≤ |t-a| ∧ |t-m| ≤ |m-a|/2 ∧
    Real.exp (max 1 data.field.lip * (B.T - (-B.Tbar)))^2 * |t-m| ≤ |m-a|/4 := by
  have u := c.fit.1.toLarge
  have small := u.tiny ((u.unit (Real.exp_pos _).le c.fit.1.step).pow 2) (by decide)
  have e : roughDelta n ^ (2:ℕ) ≤ roughDelta n := pow_le_of_le_one u.dp.le u.ds (by decide)
  have clock₀ := rough_short_successor_clock u.dp (e.trans (u.small.le.trans (by norm_num)))
    ((mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans small.le) sep (near.trans (span_short u))
  exact ⟨(span_short u).trans clock₀.1,clock₀.2⟩

end
end NewtonI.Coarse.Single
