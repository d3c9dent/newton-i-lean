import NewtonI.Occupy.Witness
import NewtonI.Pins.Newtime

open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords.Residence
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Weights
open NewtonI.Coarse (phaseAt)
open NewtonI.Spread (Short shortTime)
open CoulombR3.Section3.TwoChords.Residence (geometric negative_time)

set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 4500

variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
    {A : Cover.Family} {P : Trial A} {e f g : Physical.Edge A.n} {i j z : Fin A.n}
    {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {s t t' p q Q H W a b d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3} {bg : Physical.Background} {err : ℝ} {h₀ : 0 < err}


open Particles

lemma genuine (a : ¬P.P.tiny e) : equivalent P e.l e.r := by
  have c : 10^8 ≤ A.T*A.b := by rw [P.scale]; exact P.ready.arc.1
  have b : 4 ≤ Real.sqrt A.b := (Real.le_sqrt (by norm_num) A.bp.le).mpr
    (by linarith only [c,mul_le_of_le_one_left A.bp.le A.D.B.hT_le_one])
  have l := b.trans (((Pair.start_iff P.P.x A.b).mp P.init.start e.l e.r e.ne).2 a).le
  have r : 0 < P.P.r e.l e.r 0 := P.P.rr e.ne P.P.zero
  have q : 0 < P.P.qAt e.l e.r 0 := P.G.QQ e
  have m : 4 ≤ (A.n:ℝ)*P.P.r e.l e.r 0*(P.P.qAt e.l e.r 0)^2 := by
    unfold Physical.Prefix.qAt Physical.Prefix.r Physical.Prefix.y
    rw [P.P.regular.initial]
    exact l
  have k : Real.sqrt (((A.n:ℝ)*P.P.r e.l e.r 0)⁻¹) ≤ P.P.qAt e.l e.r 0/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [inv_le_iff_one_le_mul₀ (mul_pos P.P.nn r)]
    linarith only [m]
  have h : P.P.qAt e.l e.r 0 ≤ P.P.r e.l e.r 0 + ‖P.P.v e.l e.r 0‖ +
      Real.sqrt (((A.n:ℝ)*P.P.r e.l e.r 0)⁻¹) := min_le_right ..
  unfold equivalent
  linarith only [h,k]

def const (A : Cover.Family) := (6 + 2 * A.H) * (2 * A.M)

lemma isolated_scale (st : P.Stopped) (hp : P.passing e) (t : ℝ) (ht : t ∈ P.P.J) :
    A.T*P.G.Q e/2 ≤ P.P.qAt e.l e.r t ∧
      P.P.qAt e.l e.r t ≤ const A*(1+Real.sqrt (P.G.θ e))*P.G.Q e := by
  have z := (P.arc st hp).speed_scale ht
  rw [P.arc_Q st hp,P.arc_q st hp,P.arc_theta st hp] at z
  exact z

lemma isolated_speed (st : P.Stopped) (hp : P.passing e) (ht : t ∈ P.P.J)
    (sh : P.G.θ e ≤ 1) :
    ‖P.P.v e.l e.r t‖ ≤ 2 * const A * P.G.Q e := by
  let F := P.arc st hp
  have v := F.velocity ht
  have z := F.fall_max ht
  have w : F.θ ≤ 1 := (P.arc_theta st hp).le.trans sh
  have d : Real.sqrt F.θ ≤ 1 := by simpa using Real.sqrt_le_sqrt w
  have u := mul_le_of_le_one_left F.QQ.le d
  have h : ‖F.v t‖ ≤ 2 * F.C * F.Q := by
    unfold Passage.Arc.C
    linarith only [v,z,u,mul_le_mul_of_nonneg_right F.support F.QQ.le,
      mul_nonneg F.HH (mul_pos F.MM F.QQ).le,F.QQ]
  have hv : F.v t = P.P.v e.l e.r t := P.P.ug _ _ _
  rw [hv,show F.Q = P.G.Q e from P.arc_Q st hp] at h
  exact h


end
end NewtonI.TwoChords.Residence

