import NewtonI.Binary.Flow

/-! Newton-I (smoothpair), in the variables of the manuscript.
The centre is not rescaled. In the relative equation the exact term
-2 K(y) is valid through the first hit, including its endpoint. -/
open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Binary
open Particles
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192

def relX (S : ℝ) (z : Two) := S⁻¹ • ((z 0).1 - (z 1).1)
def relU (S : ℝ) (z : Two) := S⁻¹ • ((z 0).2 - (z 1).2)
def meanX (z : Two) := (1/2:ℝ) • ((z 0).1 + (z 1).1)
def meanU (z : Two) := (1/2:ℝ) • ((z 0).2 + (z 1).2)
def centre (z : Two) := (meanX z,meanU z)
def relative (S : ℝ) (z : Two) := (relX S z,relU S z)
def hamiltonian (S : ℝ) (z : Two) := Pair.energy 1 (relX S z) (relU S z)

lemma centre_eq (z : Two) : centre z = (1/2:ℝ) • (z 0 + z 1) := rfl
lemma relative_eq (S : ℝ) (z : Two) : relative S z = S⁻¹ • (z 0 - z 1) := rfl
lemma relX_cont (S : ℝ) : Continuous (relX S) := by unfold relX; fun_prop
lemma relU_cont (S : ℝ) : Continuous (relU S) := by unfold relU; fun_prop

def tide (B : NewtonBackground) (S t : ℝ) (y c : R3) :=
  S⁻¹ • (B.E t (c + (S/2) • y) - B.E t (c - (S/2) • y))
def meanField (B : NewtonBackground) (S t : ℝ) (y c : R3) :=
  (1/2:ℝ) • (B.E t (c + (S/2) • y) + B.E t (c - (S/2) • y))

namespace Setup
variable (D : Setup) {t s : ℝ}
lemma half (z : Two) : (D.S/2) • relX D.S z = (1/2:ℝ) • ((z 0).1 - (z 1).1) := by
  rw [relX,smul_smul,show D.S/2*D.S⁻¹ = 1/2 by have := D.hs; field_simp]

lemma plus (z : Two) : meanX z + (D.S/2) • relX D.S z = (z 0).1 := by
  rw [D.half,meanX]; module
lemma minus (z : Two) : meanX z - (D.S/2) • relX D.S z = (z 1).1 := by
  rw [D.half,meanX]; module

def y (x : Two) (t : ℝ) := relX D.S (D.trace x t)
def u (x : Two) (t : ℝ) := relU D.S (D.trace x t)
def c (x : Two) (t : ℝ) := meanX (D.trace x t)
def a (x : Two) (t : ℝ) := meanU (D.trace x t)
def F (x : Two) (t : ℝ) := tide D.B D.S t (D.y x t) (D.c x t)
def J (x : Two) (t : ℝ) := meanField D.B D.S t (D.y x t) (D.c x t)

lemma F_eq (x : Two) (t : ℝ) : D.F x t =
    D.S⁻¹ • (D.B.E t (D.trace x t 0).1 - D.B.E t (D.trace x t 1).1) := by
  rw [F,tide,y,c,D.plus,D.minus]
lemma J_eq (x : Two) (t : ℝ) : D.J x t =
    (1/2:ℝ) • (D.B.E t (D.trace x t 0).1 + D.B.E t (D.trace x t 1).1) := by
  rw [J,meanField,y,c,D.plus,D.minus]

lemma cy (x : Two) : ContinuousOn (D.y x) (Icc 0 D.B.T) :=
  (relX_cont D.S).comp_continuousOn (D.cont x)
lemma cu (x : Two) : ContinuousOn (D.u x) (Icc 0 D.B.T) :=
  (relU_cont D.S).comp_continuousOn (D.cont x)
lemma cF (x : Two) : ContinuousOn (D.F x) (Icc 0 D.B.T) := by
  have he (i : Fin 2) : ContinuousOn (fun t => D.B.E t (D.trace x t i).1) (Icc 0 D.B.T) :=
    D.B.hE_cont.comp (continuousOn_id.prodMk
      ((continuous_apply i).comp_continuousOn (D.cont x)).fst) (fun _ h => ⟨h,trivial⟩)
  rw [show D.F x = _ from funext (D.F_eq x)]
  exact (continuousOn_const (c:=D.S⁻¹)).smul ((he 0).sub (he 1))

lemma tide_bound (x : Two) (ht : t ∈ Icc 0 D.B.T) :
    ‖D.F x t‖ ≤ D.B.L0 * ‖D.y x t‖ := by
  rw [D.F_eq,norm_smul,y,relX,norm_smul,mul_left_comm D.B.L0]
  exact mul_le_mul_of_nonneg_left (D.B.hE_lip t ht _ _) (norm_nonneg _)
lemma mean_bound (x : Two) (ht : t ∈ Icc 0 D.B.T) : ‖D.J x t‖ ≤ D.B.Emax := by
  rw [D.J_eq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans
  linarith [D.B.hE_bound t ht (D.trace x t 0).1,D.B.hE_bound t ht (D.trace x t 1).1]

lemma force_zero (x : Two) (t : ℝ) :
    force D.B D.S D.R t (positions (D.trace x t)) 0 =
      D.S • cut D.R (D.y x t) + D.B.E t (D.trace x t 0).1 := rfl
lemma force_one (x : Two) (t : ℝ) :
    force D.B D.S D.R t (positions (D.trace x t)) 1 =
      -(D.S • cut D.R (D.y x t)) + D.B.E t (D.trace x t 1).1 := by
  change D.S • cut D.R (D.S⁻¹ • ((D.trace x t 1).1 - (D.trace x t 0).1)) + _ = _
  rw [← neg_sub,smul_neg,cut_neg,smul_neg]
  rfl

theorem dc (x : Two) (ht : t ∈ Icc 0 D.B.T) :
    HasDerivWithinAt (D.c x) (D.a x t) (Icc 0 D.B.T) t :=
  ((D.dx x ht 0).add (D.dx x ht 1)).const_smul (1/2:ℝ)

theorem da (x : Two) (ht : t ∈ Icc 0 D.B.T) :
    HasDerivWithinAt (D.a x) (D.J x t) (Icc 0 D.B.T) t := by
  refine (((D.dv x ht 0).add (D.dv x ht 1)).const_smul (1/2:ℝ)).congr_deriv ?_
  rw [D.force_zero,D.force_one,D.J_eq]
  abel

theorem dy (x : Two) (ht : t ∈ Icc 0 D.B.T) :
    HasDerivWithinAt (D.y x) (D.u x t) (Icc 0 D.B.T) t :=
  ((D.dx x ht 0).sub (D.dx x ht 1)).const_smul D.S⁻¹

theorem du (x : Two) (ht : t ∈ Icc 0 D.B.T) (hd : D.R ≤ ‖D.y x t‖) :
    HasDerivWithinAt (D.u x) (Pair.acceleration 1 (D.y x t) (D.F x t)) (Icc 0 D.B.T) t := by
  refine (((D.dv x ht 0).sub (D.dv x ht 1)).const_smul D.S⁻¹).congr_deriv ?_
  rw [D.force_zero,D.force_one,D.F_eq,cut_exact D.hr hd,Pair.acceleration,gravity,
    smul_sub,smul_add,smul_add,smul_neg D.S⁻¹,inv_smul_smul₀ D.hs.ne']
  module

theorem orbit (x : Two) (hs : s ∈ Icc 0 D.B.T) (hd : ∀ t ∈ Icc 0 s, D.R ≤ ‖D.y x t‖) :
    Pair.Orbit s 1 D.B.L0 (D.y x) (D.u x) 0 (D.F x) := by
  have hi : Icc 0 s ⊆ Icc 0 D.B.T := Icc_subset_Icc_right hs.2
  exact ⟨hs.1,one_pos,D.B.hL0,fun _ h => D.hr.trans_le (hd _ h),
    fun _ h => by simpa using (D.dy x (hi h)).mono hi,
    fun _ h => (D.du x (hi h) (hd _ h)).mono hi,continuousOn_const,(D.cF x).mono hi,
    fun _ h => D.tide_bound x (hi h)⟩

end Setup
end
end NewtonI.Binary
