import NewtonI.Dress.Response
import NewtonI.Transfer.Augment

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Dress
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Interval
set_option maxRecDepth 3500
variable {a b t u v r M B p c d ξ : ℝ} {ι : Type} [Fintype ι]

open Linear Linear.System
set_option synthInstance.maxSize 8192

def join (x y : R3) := injX x + injY y
lemma left_join (x y : R3) : outX (join x y) = x := by
  rw [join,map_add]; exact add_zero x
lemma right_join (x y : R3) : outY (join x y) = y := by
  rw [join,map_add]; exact zero_add y
lemma pair_ext {z w : Phase} (h : outX z = outX w) (g : outY z = outY w) : z = w := by
  calc
    _ = join (outX z) (outY z) := (Linear.System.split _).symm
    _ = _ := by rw [h,g]; exact Linear.System.split _

def Q : Endo Phase := injX.comp (outX-outY) + injY.comp (outX+outY)
def U : Endo Phase := injX.comp ((1/2:ℝ) • (outY+outX)) + injY.comp ((1/2:ℝ) • (outY-outX))
lemma apply_Q (z : Phase) : Q z = join (outX z-outY z) (outX z+outY z) := rfl
lemma apply_U (z : Phase) :
    U z = join ((1/2:ℝ) • (outY z+outX z)) ((1/2:ℝ) • (outY z-outX z)) := rfl
lemma UQ (z : Phase) : U (Q z) = z := by
  apply pair_ext <;> simp only [apply_U,apply_Q,left_join,right_join] <;> module
lemma QU (z : Phase) : Q (U z) = z := by
  apply pair_ext <;> simp only [apply_U,apply_Q,left_join,right_join] <;> module

lemma norm_Q (z : Phase) : ‖Q z‖ = Real.sqrt 2 * ‖z‖ := by
  have h : ‖Q z‖^2 = (Real.sqrt 2 * ‖z‖)^2 := by
    rw [phase_norm_sq,apply_Q,left_join,right_join,add_comm,
      parallelogram_law_with_norm ℝ,mul_pow,Real.sq_sqrt (by norm_num),phase_norm_sq]
  exact le_antisymm (le_of_sq_le_sq h.le (by positivity)) (le_of_sq_le_sq h.ge (norm_nonneg _))

def bothQ (z : Phase × Phase) := (Q z.1,Q z.2)
lemma norm_bothQ (z : Phase × Phase) : ‖bothQ z‖ = Real.sqrt 2 * ‖z‖ := by
  simp only [bothQ,Prod.norm_def,norm_Q,mul_max_of_nonneg _ _ (Real.sqrt_nonneg 2)]

end
end NewtonI.Dress
