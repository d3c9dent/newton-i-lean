import CoulombR3.Section3.CoordinatesBase
import CoulombR3.Section3.DiagonalTheorem
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open Exterior
variable [CompleteSpace E] [FiniteDimensional ℝ E]
    [CompleteSpace F]

lemma trip_step (ha : 0 ≤ a) (A : Path a (Op E)) (I : Trip a) (x : E) :
    Prim I.duration (fun t => step ha A (I.atTime t) I.src x)
      (fun t => I.sign • curve ha A (I.atTime t) (step ha A (I.atTime t) I.src x)) := by
  let z (t) := evolution ha A t (back ha A I.src x)
  let f (t) := curve ha A t (z t)
  have cont : Continuous f := (cont_curve ha A).clm_apply (cont_curve ha (solve ha A _))
  have ci : Continuous I.atTime := by unfold Trip.atTime; fun_prop
  refine ⟨(continuous_const.smul (cont.comp ci)).intervalIntegrable _ _,?_⟩
  intro t ht
  change z (I.atTime t) - z (I.atTime 0) = ∫ u in (0:ℝ)..t, I.sign • f (I.atTime u)
  have e (u) (h : u ∈ Icc 0 I.duration) :
      z (I.atTime u) = back ha A I.src x + ∫ r in (0:ℝ)..I.atTime u, f r :=
    evolves ha A _ (I.mem u h)
  rw [e t ht,e 0 ⟨le_rfl,I.nn⟩,add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _),
    intervalIntegral.integral_smul]
  exact (intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=t) f I.sign I.src).symm

omit [CompleteSpace F] in
lemma generator_val {I : Type} (u : Trip a) (J : Family I) (B : Field I F)
    (t : ℝ) (x : F × F) :
    generator u J B t x = u.sign • (x.2,totalField J B (u.atTime t) x.1) := by
  rw [generator,block_apply]
  unfold totalField signed
  rw [← Finset.smul_sum,smul_apply]
  rfl

theorem signed_step {I : Type} {J : Family I} {B : Field I F} {u : Trip a}
    {k : Kernel I} {R : Op (F × F)}
    (ha : 0 ≤ a) (A : Path a (Op E)) (D : E →L[ℝ] F × F)
    (h : ∀ t ∈ Icc 0 a, ∀ x, D (curve ha A t x) = ((D x).2,totalField J B t (D x).1))
    (q : Coeff k a J B) (bk : Limited k a) (tr : Transfer u J B R) (x : E) :
    D (step ha A u.dst u.src x) = R (D x) := by
  obtain ⟨Φ,b,rfl⟩ := tr
  obtain ⟨K,hK⟩ := q.ready bk u
  let z := fun t => D (step ha A (u.atTime t) u.src x)
  have sol : Prim u.duration z (fun t => generator u J B t (z t)) := by
    refine ((trip_step ha A u x).map D).congr u.nn ?_
    intro t ht
    simp only [z,map_smul,generator_val,h _ (u.mem t (Ioc_subset_Icc_self ht))]
  have start : z 0 = Φ 0 (D x) := by simp [z,Trip.start,step,b.1]
  have e := hK.unique sol (b.solution _) start (show u.duration ∈ Icc 0 u.duration from ⟨u.nn,le_rfl⟩)
  simpa only [z,Trip.finish] using e

end
end CoulombR3.Section3.Coordinates
