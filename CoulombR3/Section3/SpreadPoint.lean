import CoulombR3.Section3.SpreadMark
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume Lag
variable {B : ExtendedBackground} {L : RoughSpatialField}
  {data : RoughFieldData B.Tbar B.T}
  {T R a A d b C r u s D₁ p q t W U Q : ℝ} {z : PhasePoint} {j : RoughPin} {K : ℝ≥0∞}

variable {c M₁ : ℝ} {ρ : RoughPin → ℝ≥0∞}

def fee (N T a A R : ℝ) := 1 + markFee T a R A * Real.log N
def atom (C p q : ℝ) (z : PhasePoint) : ℝ≥0∞ :=
  (Lag.box (C*p) (C*q)).indicator (fun _ => ENNReal.ofReal ((p^3*q)⁻¹)) z
lemma atom_m (C p q : ℝ) : Measurable (atom C p q) :=
  measurable_const.indicator (Metric.isClosed_closedBall.measurableSet.prod
    Metric.isClosed_closedBall.measurableSet)

structure Point (N R H p q : ℝ) (j : RoughPin) (price : ℝ≥0∞) : Prop where
  pos : Limited N p
  vel : Limited N q
  low : N^(-(1/3:ℝ)) ≤ q
  cap : q ≤ tall R
  order : p ≤ (R+4)*q
  box : j.2 ∈ Lag.box ((R+4)*p) ((R+4)*q)
  bound : price ≤ ENNReal.ofReal (H/(p^3*q))

def Fits (N R T a H : ℝ) (f : RoughPin → ℝ≥0∞) :=
  ∀ j, f j ≠ 0 → j.1 ∈ Icc (-a) T ∧ ∃ p q, Point N R H p q j (f j)

namespace Sample
variable (h : Sample N c R T a A)
include h
lemma pn : 0 < N := by linarith [h.big]
lemma one : 1 ≤ N := by linarith [h.big]
lemma floor : N^(-3:ℝ) ≤ N^(-(1/3:ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le h.one (by norm_num)
lemma height : R+4 ≤ tall R := by unfold tall; nlinarith [h.rad]
lemma paid : 1 ≤ fee N T a A R := by
  have := markFee_pos h.stop h.start (zero_lt_one.trans_le h.rad) h.pay
  have := log_pos_of_three_le h.big
  unfold fee
  exact le_add_of_nonneg_right (by positivity)

lemma actual {z : PhasePoint} (m : z ∈ FreePin.phase N c R)
    (rt : rate N a (blockLen T N) A s (t,z) ≠ 0) (l : s ≤ T) :
    t ∈ Icc (-a) T ∧ Point N R (fee N T a A R) ‖z.1‖ (scale N z)
      (t,Restoration.castPin t z) (rate N a (blockLen T N) A s (t,z)) := by
  have v := physical_mark h.big h.rad h.min m
  have w := h.height
  have r := h.rad
  obtain ⟨k,i,j⟩ := v.cast_bound rt l h.stop h.start
  refine ⟨k,⟨h.csmall.trans m.1,(m.2.1.trans (by linarith : R ≤ tall R)).trans h.fits⟩,
    ⟨h.floor.trans v.low,(v.q1.trans (by linarith : 1 ≤ tall R)).trans h.fits⟩,
    v.low,v.q1.trans (by linarith),v.rq.trans (by gcongr <;> linarith [v.qp]),?_,
    (v.point h.stop h.start h.pay s t).trans ?_⟩
  · rw [Lag.box_mem]
    dsimp
    constructor
    · exact i.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · refine j.trans ?_; exact mul_le_mul_of_nonneg_right (by linarith) v.qp.le
  · apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg (by positivity) v.qp.le)

lemma basic : Fits N R T a (fee N T a A R) (free N c R a T A) := by
  rintro ⟨t,z⟩ f
  have v := show Restoration.castPin t (pre (t,z)).2 = z by simp [pre,Restoration.castPin]
  unfold free at *
  split at f
  next m =>
    rw [ite_eq_left m]
    obtain ⟨l,q⟩ := h.actual (s:=T) (t:=t) m f le_rfl
    rw [v] at q
    exact ⟨l,_,_,q⟩
  contradiction
end Sample

end
end CoulombR3.Section3.Spread
