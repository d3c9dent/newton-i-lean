import NewtonI.Weights.Enhance

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

/-! The piecewise affine ramps use the exponents in (enhance) and
(impstop). The multiplier tests the positive mass of the raw weight. -/

def ramp (a b w : ℝ) := min 1 (max 0 ((w-a)/(b-a)))
lemma ramp_nn (a b w : ℝ) : 0 ≤ ramp a b w :=
  le_min zero_le_one (le_max_left _ _)
lemma ramp_one (a b w : ℝ) : ramp a b w ≤ 1 := min_le_left _ _
lemma ramp_cont (a b : ℝ) : Continuous (ramp a b) := by unfold ramp; fun_prop
lemma ramp_mono {a b : ℝ} (hab : a < b) : Monotone (ramp a b) := fun _ _ h =>
  min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (sub_nonneg.mpr hab.le)))
lemma ramp_low {a b w : ℝ} (hab : a < b) (hw : w ≤ a) : ramp a b w = 0 := by
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw)
    (sub_nonneg.mpr hab.le)),min_eq_right zero_le_one]
lemma ramp_high {a b w : ℝ} (hab : a < b) (hw : b ≤ w) : ramp a b w = 1 := by
  rw [ramp,min_eq_left]
  exact (one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub hw le_rfl) |>.trans
    (le_max_right _ _)

namespace Pulse
variable (P : Pulse)

def ψ := ramp (P.N^(0.06:ℝ)) (P.N^(0.08:ℝ))
def φ := ramp (P.N^(0.08:ℝ)) (P.N^(0.1:ℝ))
def slow (b c : ℝ) := P.S*b < P.Q ∧ P.Q < P.N^(-c)
open scoped Classical in
def multiplier (b c D : ℝ) := if P.slow b c then 1+P.N^D * P.ψ P.raw.pos else 1

lemma ψ_order : P.N^(0.06:ℝ) < P.N^(0.08:ℝ) :=
  Real.rpow_lt_rpow_of_exponent_lt (by linarith [P.sample]) (by norm_num)
lemma φ_order : P.N^(0.08:ℝ) < P.N^(0.1:ℝ) :=
  Real.rpow_lt_rpow_of_exponent_lt (by linarith [P.sample]) (by norm_num)

lemma mult_bounds (b c D : ℝ) :
    1 ≤ P.multiplier b c D ∧ P.multiplier b c D ≤ 1+P.N^D := by
  have hn := Real.rpow_nonneg P.nn.le D
  unfold multiplier
  split_ifs
  · exact ⟨le_add_of_nonneg_right (mul_nonneg hn (ramp_nn _ _ _)),
      add_le_add le_rfl (mul_le_of_le_one_right hn (ramp_one _ _ _))⟩
  · exact ⟨le_rfl,le_add_of_nonneg_right hn⟩

lemma mult_low {b c D : ℝ} (h : P.raw.pos ≤ P.N^(0.06:ℝ)) :
    P.multiplier b c D = 1 := by
  simp [multiplier,ψ,ramp_low P.ψ_order h]

lemma mult_high {b c D : ℝ} (hs : P.slow b c) (h : P.N^(0.08:ℝ) ≤ P.raw.pos) :
    P.multiplier b c D = 1+P.N^D := by
  simp [multiplier,hs,ψ,ramp_high P.ψ_order h]

lemma mult_active {b c D : ℝ} (h : 1 < P.multiplier b c D) :
    P.slow b c ∧ P.N^(0.06:ℝ) < P.raw.pos := by
  refine ⟨?_,lt_of_not_ge fun hw => h.ne (P.mult_low hw).symm⟩
  by_contra hh
  simp [multiplier,hh] at h
end Pulse

end
end NewtonI.Weights
