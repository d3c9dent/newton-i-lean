import NewtonI.Dress.Basis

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
def diag (D F : Endo R3) : Endo Phase :=
  injX.comp (D.comp outX) + injY.comp (F.comp outY)
lemma diag_apply (D F : Endo R3) (z : Phase) :
    diag D F z = join (D (outX z)) (F (outY z)) := rfl
lemma diag_le (D F : Endo R3) : ‖diag D F‖ ≤ ‖D‖+‖F‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  apply (phase_le _).trans
  rw [diag_apply,left_join,right_join,add_mul]
  exact add_le_add ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (outX_norm z) (norm_nonneg _)))
    ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (outY_norm z) (norm_nonneg _)))
lemma cdiag {D F : ℝ → Endo R3} {s : Set ℝ} (hd : ContinuousOn D s) (hf : ContinuousOn F s) :
    ContinuousOn (fun u => diag (D u) (F u)) s :=
  ((continuousOn_const (c:=injX)).clm_comp (hd.clm_comp (continuousOn_const (c:=outX)))).add
    ((continuousOn_const (c:=injY)).clm_comp (hf.clm_comp (continuousOn_const (c:=outY))))

def coupled (L : Endo R3) : Endo Phase := (injX-injY).comp (L.comp (outX-outY))
lemma coupled_apply (L : Endo R3) (z : Phase) :
    coupled L z = join (L (outX z-outY z)) (L (outY z-outX z)) := by
  rw [← neg_sub (outX z),map_neg,join,map_neg,← sub_eq_add_neg]; rfl
lemma ccoupled {L : ℝ → Endo R3} {s : Set ℝ} (hl : ContinuousOn L s) :
    ContinuousOn (fun u => coupled (L u)) s :=
  (continuousOn_const (c:=injX-injY)).clm_comp (hl.clm_comp (continuousOn_const (c:=outX-outY)))

lemma Q_coupled (L : Endo R3) (z : Phase) :
    Q (coupled L z) = injX (((2:ℝ) • L) (outX (Q z))) := by
  rw [apply_Q,apply_Q,coupled_apply,left_join,right_join,left_join,← neg_sub (outX z),map_neg]
  change join _ _ = injX ((2:ℝ) • L (outX z - outY z))
  rw [join,add_neg_cancel,map_zero,add_zero,sub_neg_eq_add,two_smul]

end
end NewtonI.Dress
