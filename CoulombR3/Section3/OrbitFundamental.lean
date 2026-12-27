import CoulombR3.Section3.OrbitTransfer
open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal
namespace CoulombR3.Section3.Orbit
open Section1 Section2 Section2.Particles Diagonal
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} [TopologicalSpace I] [CompactSpace I]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]


variable [CompleteSpace E] {a : ℝ}

def evolution (ha : 0 ≤ a) (A : Path a (Op E)) (t : ℝ) : Op E :=
  kernel ha A (projIcc 0 a ha t)

lemma evolve (ha : 0 ≤ a) (A : Path a (Op E)) (x : E) (t : ℝ) :
    evolution ha A t x = curve ha (solve ha A x) t := rfl

lemma evolves (ha : 0 ≤ a) (A : Path a (Op E)) (x : E) {t : ℝ} (ht : t ∈ Icc 0 a) :
    evolution ha A t x =
      x + ∫ s in (0:ℝ)..t, curve ha A s (evolution ha A s x) := by
  have z := congrArg (fun g : Path a E => g ⟨t,ht⟩) (solve_eq ha A x)
  rw [evolve,at_curve ha _ ht]
  exact z

lemma start (ha : 0 ≤ a) (A : Path a (Op E)) :
    evolution ha A 0 = ContinuousLinearMap.id ℝ E := by
  ext x
  rw [evolves ha A x (show (0:ℝ) ∈ Icc 0 a from ⟨le_rfl,ha⟩)]
  simp

theorem fundamental (ha : 0 ≤ a) (A : Path a (Op E)) :
    Fundamental a (curve ha A) (evolution ha A) := by
  obtain ⟨Φ,initial,prim⟩ := (adapt ha A).fundamental
  have p : Fundamental a (curve ha A) Φ := ⟨initial,prim⟩
  have eq : EqOn (evolution ha A) Φ (Icc 0 a) := by
    intro t ht
    ext x
    have c : Continuous (fun s => evolution ha A s x) := cont_curve ha (solve ha A x)
    have w : Prim a (fun s => evolution ha A s x)
        (fun s => curve ha A s (evolution ha A s x)) := by
      refine ⟨((cont_curve ha A).clm_apply c).intervalIntegrable _ _,?_⟩
      intro u hu
      rw [evolves ha A x hu,start,ContinuousLinearMap.id_apply,add_sub_cancel_left]
    exact (adapt ha A).unique w (p.solution x) (by rw [initial,start]) ht
  refine ⟨start ha A,?_⟩
  have eq' : EqOn (fun s => (curve ha A s).comp (evolution ha A s))
      (fun s => (curve ha A s).comp (Φ s)) (Icc 0 a) := fun t ht => by dsimp only; rw [eq ht]
  constructor
  · apply prim.int.congr
    intro s hs
    rw [uIoc_of_le ha] at hs
    exact (eq' (Ioc_subset_Icc_self hs)).symm
  intro t ht
  rw [eq ht,eq (show (0:ℝ) ∈ Icc 0 a from ⟨le_rfl,ha⟩),prim.eq _ ht]
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1
  exact fun _ hu => (eq' ⟨hu.1.le,hu.2.le.trans ht.2⟩).symm

end
end CoulombR3.Section3.Orbit
