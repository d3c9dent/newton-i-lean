import CoulombR3.Section3.CoordinatesKick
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


variable {V : Set (Fin n)}

namespace Layout
variable (L : Layout V)

def forward (ha : 0 ≤ a) (A : Path a (Op (State n))) (u : ℝ) :
    Phases V →L[ℝ] State n :=
  (evolution ha A u).comp (put V)

def firstVariation (ha : 0 ≤ a) (A B : Path a (Op (State n))) : Op (Phases V) :=
  (L.sample ha).comp ((resolvent ha A).comp
    ((linPart ha B).comp ((solve ha A).comp (put V))))

theorem derivative (ha : 0 ≤ a) (A B : Path a (Op (State n))) (r : ℝ) (x : Phases V) :
    HasDerivAt (fun s => L.matrix ha (stage A B s) x)
      (L.firstVariation ha (stage A B r) B x) r :=
  (L.sample ha).hasFDerivAt.comp_hasDerivAt r (differentiable_solve ha A B r (put V x))

def integrand (ha : 0 ≤ a) (A B : Path a (Op (State n))) (u : ℝ) : Op (Phases V) :=
  (L.source ha A u).comp ((curve ha B u).comp (forward (V:=V) ha A u))

theorem integrand_int (ha : 0 ≤ a) (A B : Path a (Op (State n))) (x : Phases V) :
    IntegrableOn (fun u => L.integrand ha A B u x) (Icc 0 a) :=
  L.source_int ha A ((cont_curve ha (app B (solve ha A (put V x)))).integrableOn_Icc)

/-- Differentiate the actual measurement matrix with time held fixed. -/
theorem first_integral (ha : 0 ≤ a) (fit : L.Fits a) (A B : Path a (Op (State n))) (x : Phases V) :
    L.firstVariation ha A B x = ∫ u in Icc 0 a, L.integrand ha A B u x := by
  let z := solve ha A (put V x)
  let f := curve ha (app B z)
  have i : IntegrableOn f (Icc 0 a) := (cont_curve ha _).integrableOn_Icc
  funext v
  exact (congrArg (L.row v) (response_deriv ha A B z (show L.anchor v ∈ Icc 0 a from
    ⟨le_max_right _ _,fit v⟩))).trans (L.source_integral ha A i fit v).symm

theorem matrix_cont (ha : 0 ≤ a) (A B : Path a (Op (State n))) :
    Continuous (fun r => L.matrix ha (stage A B r)) := by
  rw [continuous_clm_apply]
  exact fun x => continuous_iff_continuousAt.mpr fun r => (L.derivative ha A B r x).continuousAt
end Layout

end
end CoulombR3.Section3.Coordinates
