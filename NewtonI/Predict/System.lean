import NewtonI.Predict.Field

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


structure System where
  m : ℝ
  ρ : ℝ
  T : ℝ
  mass : 0 < m
  floor : 0 < ρ
  time : 0 < T

namespace System
variable (P : System) {j : Aug}

def span := Icc (-P.T) P.T
lemma zero : 0 ∈ P.span := ⟨neg_nonpos.mpr P.time.le,P.time.le⟩
lemma cont {z : ℝ → Aug} (h : ContinuousOn z P.span) :
    ContinuousOn (fun t => field P.m P.ρ t (z t)) P.span :=
  (field_cont P.mass.le P.floor 0).comp_continuousOn h

def flow : RoughIntegralFlow (-P.T) P.T 0 (field P.m P.ρ) :=
  RoughIntegralFlow.construct P.zero (lip_nn P.mass.le P.floor) _
    (fun _ hz => (P.cont hz).integrableOn_Icc)
    (fun t _ => field_lip P.mass.le P.floor t)

abbrev path (x : Aug) := P.flow.atPhase x

lemma initial (x : Aug) : P.path x 0 = x := P.flow.initial P.zero x

lemma derivative (x : Aug) (ht : t ∈ P.span) :
    HasDerivWithinAt (P.path x) (field P.m P.ρ t (P.path x t)) P.span t := by
  have : Fact (t ∈ Icc (-P.T) P.T) := ⟨ht⟩
  have hc := P.cont (P.flow.continuousOn x)
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (a:=0) (s:=Icc (-P.T) P.T)
    (hc.mono (uIcc_subset_Icc P.zero ht) |>.intervalIntegrable)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hd.const_add x).congr (fun r h => P.flow.equation x r h) (P.flow.equation x t ht)

lemma first (x : Aug) (ht : t ∈ P.span) : (P.path x t).1 = x.1 := by
  have hi := ((P.cont (P.flow.continuousOn x)).mono (uIcc_subset_Icc P.zero ht)).intervalIntegrable (μ:=volume)
  have he := (ContinuousLinearMap.fst ℝ ℝ PhasePoint).intervalIntegral_comp_comm hi
  rw [path,P.flow.equation x t ht,Prod.fst_add]
  change (∫ _ in (0:ℝ)..t, (0:ℝ)) = (∫ r in (0:ℝ)..t, field P.m P.ρ r (P.flow.atPhase x r)).1 at he
  rw [←he]
  simp [field]

lemma joint : ContinuousOn (uncurry P.path) (univ ×ˢ P.span) := by
  let L := Real.exp (lip P.m P.ρ*P.T)
  have hl := lip_nn P.mass.le P.floor
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith _
    (⟨L,(Real.exp_pos _).le⟩ : ℝ≥0) (fun j _ => P.flow.continuousOn j)
  intro t ht
  apply LipschitzOnWith.of_dist_le_mul
  intro j _ k _
  rw [dist_eq_norm,dist_eq_norm,mul_comm]
  have v := P.flow.phase_lipschitz P.zero hl
    (fun _ hz => (P.cont hz).integrableOn_Icc) (fun r _ => field_lip P.mass.le P.floor r)
    j k t ht
  refine v.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) hl

def eval (j : Aug) (t : ℝ) := P.path j (max (-P.T) (min t P.T))

lemma eval_eq (ht : t ∈ P.span) (j : Aug) : P.eval j t = P.path j t := by
  rw [eval,min_eq_left ht.2,max_eq_right ht.1]

lemma continuous_eval : Continuous (uncurry P.eval) := by
  let f := fun x : Aug × ℝ => (x.1,max (-P.T) (min x.2 P.T))
  have m : ∀ x, f x ∈ (univ ×ˢ P.span) := fun x => ⟨trivial,
    le_max_left _ _,max_le (P.zero.1.trans P.zero.2) (min_le_right ..)⟩
  exact P.joint.comp_continuous (show Continuous f by unfold f;fun_prop) m

end System

end
end NewtonI.Predict


