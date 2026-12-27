import CoulombR3.Section3.DiagonalGap
import CoulombR3.Section3.CoordinatesPropagation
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


variable [CompleteSpace E] [FiniteDimensional ℝ E]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma primitive_sum {ι : Type} (S : Finset ι) (f g : ι → ℝ → E)
    (h : ∀ i, Prim a (f i) (g i)) :
    Prim a (fun t => ∑ i ∈ S, f i t) (fun t => ∑ i ∈ S, g i t) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨intervalIntegrable_const,by simp⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(h i).int.add ih.int,?_⟩
    intro t ht
    rw [add_sub_add_comm,intervalIntegral.integral_add ((h i).subint ht) (ih.subint ht),
      (h i).eq t ht,ih.eq t ht]

omit [FiniteDimensional ℝ E] in
lemma primitive_scalar (ha : 0 ≤ a) {f g : ℝ → ℝ} {x y : ℝ → E} (p : Prim a f g) (q : Prim a x y) :
    Prim a (fun t => f t • x t) (fun t => g t • x t + f t • y t) := by
  have sub : uIcc 0 a ⊆ Icc 0 a := by rw [uIcc_of_le ha]
  exact ⟨(p.int.smul_continuousOn (q.cont.mono sub)).add
    (q.int.continuousOn_smul (p.cont.mono sub)),fun _ ht => p.smul_rule q ht⟩

/-- Product rule in integral form. Works even when the applied force jumps. -/
theorem primitive_apply {X Y : ℝ → Op E} {f g : ℝ → E} (ha : 0 ≤ a)
    (P : Prim a X Y) (Q : Prim a f g) :
    Prim a (fun t => X t (f t)) (fun t => X t (g t) + Y t (f t)) := by
  let b := Module.finBasis ℝ E
  let c := fun i => (b.coord i).toContinuousLinearMap
  have decomp (x : E) (B : Op E) :
      ∑ i, c i x • B (b i) = B x := by
    have d := congrArg B (b.sum_repr x)
    rw [map_sum] at d
    simp only [map_smul] at d
    exact d
  have p := primitive_sum Finset.univ
    (fun i t => c i (f t) • X t (b i))
    (fun i t => c i (g t) • X t (b i) + c i (f t) • Y t (b i))
    (fun i => primitive_scalar ha (Q.map (c i)) (P.map (ContinuousLinearMap.apply ℝ E (b i))))
  simp only [Finset.sum_add_distrib,decomp] at p
  exact p

end
end CoulombR3.Section3.Coordinates
