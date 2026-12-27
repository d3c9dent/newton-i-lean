import NewtonI.Dressed.Mutual
import NewtonI.Dress.Rotation
import NewtonI.Dress.Equation

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {C c B α ξ : ℝ}

open Dress Linear Linear.System
set_option synthInstance.maxSize 8192
variable (S : Trial A)

def external (J : Finset (Outside i j)) (t : ℝ) : Endo R3 :=
  ∑ x ∈ J, R.signed S (armEdge x) t
lemma c_external (J : Finset (Outside i j)) :
    ContinuousOn (R.external S J) (R.commonSet S) :=
  continuousOn_finsetSum _ (fun _ _ => R.c_signed S _)

lemma external_apply (J : Finset (Outside i j)) (t : ℝ) (v : R3) :
    R.external S J t v = ∑ x ∈ J, R.signed S (armEdge x) t v := by
  unfold external
  induction J using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | @insert x J hx ih =>
    rw [Finset.sum_insert hx,Finset.sum_insert hx,← ih]; rfl

variable (e : Edge A.n) (J : Finset (Outside e.l e.r)) (K : Finset (Outside e.r e.l))

/-- Equation (binarydiag) in the two labelled positions. -/
def pairSystem : Linear.System 0 (R.commonTime S) Phase :=
  ⟨R.common_zero S,fun t => coupled (R.signed S e t) +
    diag (R.external S J t) (R.external S K t),
    (ccoupled (R.c_signed S e)).add (cdiag (R.c_external S J) (R.c_external S K))⟩

theorem pair_equation (t : ℝ) (z : Phase) :
    outX ((R.pairSystem S e J K).L t z) =
      R.signed S e t (outX z - outY z) + ∑ x ∈ J, R.signed S (armEdge x) t (outX z) ∧
    outY ((R.pairSystem S e J K).L t z) =
      R.signed S e t (outY z - outX z) + ∑ x ∈ K, R.signed S (armEdge x) t (outY z) := by
  change outX (coupled (R.signed S e t) z + diag (R.external S J t) (R.external S K t) z) = _ ∧
    outY (coupled (R.signed S e t) z + diag (R.external S J t) (R.external S K t) z) = _
  simp only [map_add,coupled_apply,Dress.diag_apply,left_join,right_join,external_apply,eq_self,and_self]

theorem pair_difference (t : ℝ) :
    (rotate (R.pairSystem S e J K)).L t - (R.mutualSystem S e).withCentre.L t =
      conjugate (diag (R.external S J t) (R.external S K t)) := by
  ext1 z
  obtain ⟨w,rfl⟩ : ∃ w, Q w = z := ⟨U z,QU z⟩
  change conjugate ((R.pairSystem S e J K).L t) (Q w) -
    injX (((2:ℝ) • R.signed S e t) (outX (Q w))) = _
  rw [conjugate_eq,conjugate_eq,← Q_coupled]
  change Q (coupled (R.signed S e t) w + diag (R.external S J t) (R.external S K t) w) - _ = _
  rw [map_add,add_sub_cancel_left]

lemma pair_extra (t : ℝ) :
    ‖(rotate (R.pairSystem S e J K)).L t - (R.mutualSystem S e).withCentre.L t‖ ≤
      ‖R.external S J t‖ + ‖R.external S K t‖ := by
  rw [R.pair_difference]
  exact (conjugate_le _).trans (diag_le _ _)

end
end NewtonI.Physical.Trial
