import NewtonI.Predict.System

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

variable {D₀ : System} {z z' : PhasePoint} {j : Aug}

def rot (G : R3 →L[ℝ] R3) : Aug →L[ℝ] Aug :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (G.prodMap G)

lemma rot_comm (G : R3 →L[ℝ] R3) (h : ∀ x, ‖G x‖ = ‖x‖) (z : Aug) :
    field m ρ t (rot G z) = rot G (field m ρ t z) := by
  change ((0:ℝ),G z.2.2,(2*m) • core (max z.1 ρ) (G z.2.1)) =
    ((0:ℝ),G z.2.2,G ((2*m) • core (max z.1 ρ) z.2.1))
  simp [core,h,map_smul]

namespace System
variable (P : System)

lemma rotates (G : R3 →L[ℝ] R3) (h : ∀ x, ‖G x‖ = ‖x‖) (x : Aug) :
    EqOn (P.path (rot G x)) (fun t => rot G (P.path x t)) P.span := by
  have hl (t : ℝ) (_ : t ∈ Ioo (-P.T) P.T) :
      LipschitzOnWith ⟨_,lip_nn P.mass.le P.floor⟩ (field P.m P.ρ t) (univ : Set Aug) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z _ w _
    rw [dist_eq_norm,dist_eq_norm]
    exact field_lip P.mass.le P.floor t z w
  refine ODE_solution_unique_of_mem_Icc hl
    (show (0:ℝ) ∈ Ioo (-P.T) P.T from ⟨neg_lt_zero.mpr P.time,P.time⟩)
    (P.flow.continuousOn (rot G x)) (fun t ht =>
      (P.derivative (rot G x) (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun _ _ => trivial) ((rot G).continuous.comp_continuousOn (P.flow.continuousOn x))
    ?_ (fun _ _ => trivial) ?_
  · intro t ht
    rw [rot_comm G h]
    exact (rot G).hasFDerivAt.comp_hasDerivAt t
      ((P.derivative x (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  change P.path _ 0 = rot G (P.path x 0)
  rw [P.initial,P.initial]

lemma eval_rotate (G : R3 →L[ℝ] R3) (h : ∀ x, ‖G x‖ = ‖x‖) (x : Aug) (t : ℝ) :
    P.eval (rot G x) t = rot G (P.eval x t) :=
  P.rotates G h x (show max (-P.T) (min t P.T) ∈ P.span from
    ⟨le_max_left _ _,max_le (P.zero.1.trans P.zero.2) (min_le_right ..)⟩)

end System

end
end NewtonI.Predict
