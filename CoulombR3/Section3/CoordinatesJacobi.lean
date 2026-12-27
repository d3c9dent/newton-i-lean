import CoulombR3.Section3.CoordinatesVariation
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


variable [FiniteDimensional ℝ E]

def tr (A : Op E) : ℝ := LinearMap.trace ℝ E A.toLinearMap

theorem cycle [FiniteDimensional ℝ F] (g : F →L[ℝ] E) (f : E →L[ℝ] F) :
    tr (g.comp f) = tr (f.comp g) := by
  unfold tr
  exact LinearMap.trace_comp_comm' f.toLinearMap g.toLinearMap

def undo (A : Op E) : Op E :=
  if h : A.det ≠ 0 then
    (LinearMap.equivOfDetNeZero A.toLinearMap h).symm.toLinearMap.toContinuousLinearMap
  else 0

lemma left_inv {D : Op E} (h : D.det ≠ 0) (x : E) : undo D (D x) = x := by
  rw [undo,dite_eq_left h]
  exact (LinearMap.equivOfDetNeZero D.toLinearMap h).symm_apply_apply x

lemma right_inv {D : Op E} (h : D.det ≠ 0) (x : E) : D (undo D x) = x := by
  rw [undo,dite_eq_left h]
  exact (LinearMap.equivOfDetNeZero D.toLinearMap h).apply_symm_apply x

theorem jacobi {D : ℝ → Op E} {R : Op E} {r : ℝ} (h : (D r).det ≠ 0)
    (d : ∀ x, HasDerivAt (fun s => D s x) (R x) r) :
    HasDerivAt (fun s => Real.log (D s).det) (tr (R.comp (undo (D r)))) r := by
  let b := Module.finBasis ℝ E
  let C := R.comp (undo (D r))
  have e : C.toLinearMap.comp (D r).toLinearMap = R.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact congrArg R (left_inv h x)
  let M := fun s => LinearMap.toMatrix b b (D s).toLinearMap
  let P := LinearMap.toMatrix b b C.toLinearMap
  have hd (i j) : HasDerivAt (fun s => M s i j) ((P * M r) i j) r := by
    unfold M P
    rw [← LinearMap.toMatrix_comp,e]
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (d (b j))
  have t : P.trace = tr C := (LinearMap.trace_eq_matrix_trace ℝ b _).symm
  have m (s) : (M s).det = (D s).det := LinearMap.det_toMatrix b _
  have w := Diagonal.det_deriv M P r hd
  simp_rw [t,m] at w
  simpa only [mul_div_cancel_right₀ _ h] using (w.log h)

omit [FiniteDimensional ℝ E] in
theorem tr_formula (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (A : Op E) :
    tr A = ∑ i, (b.coord i) (A (b i)) := by
  rw [tr,LinearMap.trace_eq_matrix_trace ℝ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  rfl

theorem trace_integral {A : Op E} {X : ℝ → Op E}
    (i : ∀ x, IntegrableOn (fun u => X u x) (Icc 0 a))
    (e : ∀ x, A x = ∫ u in Icc 0 a, X u x) :
    IntegrableOn (fun u => tr (X u)) (Icc 0 a) ∧ tr A = ∫ u in Icc 0 a, tr (X u) := by
  let b := Module.finBasis ℝ E
  let c := fun j => (b.coord j).toContinuousLinearMap
  have hi (j) (_ : j ∈ Finset.univ) : IntegrableOn (fun u => b.coord j (X u (b j))) (Icc 0 a) :=
    (c j).integrable_comp (i (b j))
  simp_rw [tr_formula b]
  constructor
  · exact integrable_finsetSum _ hi
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro j _
  rw [e]
  exact ((c j).integral_comp_comm (i (b j))).symm

end
end CoulombR3.Section3.Coordinates
