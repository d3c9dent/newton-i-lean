import NewtonI.Tube.Tides

/-! A surviving reference arc. Its constants depend only on the fixed
window and the background data, uniformly in S, b and the chosen arc. -/
open Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Tube
open Binary Linear Pair Transfer
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 8192

def rangeConst (L : ℝ) := 1+Real.sqrt (2*energyC L)
def feedbackCost (H R L : ℝ) := 4+4*H+R*rangeConst L
def tubePower (T H R L : ℝ) :=
  responsePower T H (feedbackCost H R L) + ⌈feedbackCost H R L⌉₊ + 110

structure Model where
  D : Setup
  n : ℕ
  b : ℝ
  H : ℝ
  R : ℝ
  M : ℝ
  x : Two
  large : 2 ≤ b
  small : D.S*b ≤ 1
  field : Curvature D.B H R
  survive : Survives D n b M x
  orbit : Orbit D.B.T 1 H (D.y x) (D.u x) 0 (D.F x)
  short : D.B.T < 0.089
  quadratic : H*D.B.T^2 ≤ 1/64

namespace Model
variable (A : Model) {t : ℝ} {y : R3}

abbrev T := A.D.B.T
abbrev S := A.D.S
abbrev I := Icc 0 A.T
abbrev y₀ := A.D.y A.x
abbrev v₀ := A.D.u A.x
abbrev c₀ := A.D.c A.x
abbrev a₀ := A.D.a A.x
abbrev L := A.D.B.L0
abbrev U := rangeConst A.L
abbrev B := feedbackCost A.H A.R A.L
abbrev p := responsePower A.T A.H A.B
abbrev p₁ := tubePower A.T A.H A.R A.L
abbrev system := A.D.relativeSystem A.field.toGradient A.survive
lemma b1 : 1 ≤ A.b := by linarith [A.large]
lemma bp : 0 < A.b := by linarith [A.large]
lemma sp : 0 < A.S := A.D.hs
lemma s1 : A.S ≤ 1 := (le_mul_of_one_le_right A.sp.le A.b1).trans A.small
lemma unit : A.T ≤ 1 := A.D.B.hT_le_one
lemma up : 0 < A.U := by unfold U rangeConst; positivity
lemma hn : 0 ≤ A.H := A.field.nn
lemma rn : 0 ≤ A.R := A.field.pos
lemma B4 : 4 ≤ A.B := by
  change 4 ≤ 4+4*A.H + A.R*A.U
  linarith [A.hn,mul_nonneg A.rn A.up.le]
lemma Bp : 0 < A.B := by linarith [A.B4]
lemma p₁_eq : A.p₁ = A.p+⌈A.B⌉₊+110 := rfl
lemma hundred : 100 ≤ A.p₁ := by rw [A.p₁_eq]; omega
lemma ref_radius (ht : t ∈ A.I) : threshold A.b < ‖A.y₀ t‖ := A.survive.r _ ht

lemma reference_scale (ht : t ∈ A.I) :
    ‖A.y₀ t‖ ≤ Real.sqrt (2*energyC A.L)*A.b := by
  have hp := A.bp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (energyC_pos A.L).le)]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (A.survive.energyBounded t ht)

lemma local_scale (ht : t ∈ A.I) (hy : ‖y-A.y₀ t‖ ≤ radius A.b) :
    ‖y‖ ≤ A.U*A.b := by
  unfold U rangeConst
  linarith only [norm_sub_norm_le y (A.y₀ t),hy,radius_one A.large,A.b1,A.reference_scale ht]

theorem profile_exists :
    ∃ P : Profile A.T A.b (responseConstant A.T A.H A.B) A.p,
      P.Ω = Binary.weight A.T A.y₀ A.v₀ ∧ Robust P A.system A.B :=
  Setup.signed_transfer A.field.toGradient A.survive A.orbit A.short A.quadratic A.large A.Bp.le

def profile := A.profile_exists.choose
lemma weight_eq : A.profile.Ω = Binary.weight A.T A.y₀ A.v₀ := A.profile_exists.choose_spec.1
lemma robust : Robust A.profile A.system A.B := A.profile_exists.choose_spec.2
end Model
end
end NewtonI.Tube
