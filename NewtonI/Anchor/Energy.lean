import NewtonI.Anchor.Trajectory

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval RealInnerProductSpace
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {N M R T S s t u v a a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
  {B : NewtonBackground} {f : R3 → R3} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)

def hamiltonian (N ρ : ℝ) (x : Pair) :=
  (1/2:ℝ)*‖x.1.2‖^2 + (1/2:ℝ)*‖x.2.2‖^2 + N⁻¹ * (2/ρ - potential ρ (sep x))
def work (B : NewtonBackground) (t : ℝ) (x : Pair) :=
  inner ℝ x.1.2 (B.E t x.1.1) + inner ℝ x.2.2 (B.E t x.2.1)

lemma bound_soft (p : 0 < ρ) (w : R3) : potential ρ w ≤ 2/ρ := by
  rcases le_total ‖w‖ ρ with m|m
  · rw [Predict.soft_in m]
    field_simp
    nlinarith [sq_nonneg ‖w‖]
  rw [Predict.soft_out p m,← one_div]
  gcongr
  norm_num

lemma kinetic {d : ℝ → R3} {v : R3} (h : HasDerivAt d v t) :
    HasDerivAt (fun u => (1/2:ℝ)*‖d u‖^2) (inner ℝ (d t) v) t := by
  have k := (h.inner ℝ h).const_mul (1/2:ℝ)
  simp only [real_inner_self_eq_norm_sq] at k
  refine k.congr_deriv ?_
  rw [real_inner_comm (d t) v]
  ring

structure Differential (B : NewtonBackground) (g : R3 → R3) (X : ℝ → Pair) (t : ℝ) : Prop where
  x₁ : HasDerivAt (fun s => (X s).1.1) (X t).1.2 t
  x₂ : HasDerivAt (fun s => (X s).2.1) (X t).2.2 t
  v₁ : HasDerivAt (fun s => (X s).1.2)
    (B.E t (X t).1.1 + g (sep (X t))) t
  v₂ : HasDerivAt (fun s => (X s).2.2)
    (B.E t (X t).2.1 - g (sep (X t))) t

lemma exact_at (s : ℝ) (x : Pair) (h : t ∈ Icc 0 B.T)
    : Differential B F.force (F.solve B s x) t := by
  have d := F.deriv s x h
  have a := (ContinuousLinearMap.fst ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  have b := (ContinuousLinearMap.snd ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  simp only [dyn,clock_eq h] at a b
  exact ⟨(ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t a,
    (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t b,
    (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t a,
    (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t b⟩

lemma energy_deriv (p : 0 < ρ) (d : Differential B (fun z => N⁻¹ • core ρ z) X t) :
    HasDerivAt (fun s => hamiltonian N ρ (X s)) (work B t (X t)) t := by
  have v := hasDerivWithinAt_univ.mp (Predict.potential_deriv p
    (show HasDerivAt (fun s => sep (X s)) _ t from d.x₁.sub d.x₂).hasDerivWithinAt)
  refine (((kinetic d.v₁).add (kinetic d.v₂)).add
    ((v.const_sub (2/ρ)).const_mul N⁻¹)).congr_deriv ?_
  simp only [work,inner_add_right,inner_sub_right,real_inner_smul_right,inner_sub_left]
  ring

end
end NewtonI.Anchor
