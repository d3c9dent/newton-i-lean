import CoulombR3.Section3.CoordinatesReduction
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


variable [CompleteSpace E]

/-- Insert a continuous acceleration using one real parameter. -/
def stage (A B : Path a (Op E)) (r : ℝ) := A + r • B

def resolvent (ha : 0 ≤ a) (A : Path a (Op E)) : Op (Path a E) :=
  (inverse ha A).symm.toContinuousLinearMap

def variation (ha : 0 ≤ a) (A B : Path a (Op E)) (z : Path a E) :=
  resolvent ha A (linPart ha B z)

lemma variation_eq (ha : 0 ≤ a) (A B : Path a (Op E)) (z : Path a E) :
    variation ha A B z = linPart ha A (variation ha A B z) + linPart ha B z := by
  have h : inverse ha A (variation ha A B z) = linPart ha B z :=
    (inverse ha A).apply_symm_apply _
  exact sub_eq_iff_eq_add'.mp h

omit [CompleteSpace E] in
lemma residual_stage (ha : 0 ≤ a) (A B : Path a (Op E)) (r : ℝ) :
    residual ha (stage A B r) = residual ha A - r • linPart ha B := by
  apply ContinuousLinearMap.ext
  intro z
  change z - volumePrim ha (app (A+r • B) z) =
    z - volumePrim ha (app A z) - r • volumePrim ha (app B z)
  rw [map_add,map_smul,add_apply,smul_apply,map_add,map_smul]
  abel


theorem inverse_derivative (R : ℝ → E ≃L[ℝ] E) (D : Op E) {r : ℝ}
    (d : HasDerivAt (fun s => (R s).toContinuousLinearMap) (-D) r) (x : E) :
    HasDerivAt (fun s => (R s).symm x) ((R r).symm (D ((R r).symm x))) r := by
  let g := fun s => (R s).toContinuousLinearMap
  let I := (R r).symm.toContinuousLinearMap
  have hd : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ (Op E) I I)) (g r) :=
    hasFDerivAt_ringInverse (R r).toUnit
  have q := hd.comp_hasDerivAt r (show HasDerivAt g (-D) r from d)
  have f : Ring.inverse ∘ g = fun s => (R s).symm.toContinuousLinearMap :=
    funext fun s => Ring.inverse_unit (R s).toUnit
  rw [f,neg_apply,ContinuousLinearMap.mulLeftRight_apply,mul_neg,neg_mul,neg_neg] at q
  have p := q.clm_apply (hasDerivAt_const r x)
  rw [map_zero,add_zero] at p
  exact p

theorem inv_shift (R : ℝ → E ≃L[ℝ] E) (M D : Op E) (r : ℝ) (x : E)
    (e : ∀ s, (R s).toContinuousLinearMap = M - s • D) :
    HasDerivAt (fun s => (R s).symm x) ((R r).symm (D ((R r).symm x))) r := by
  apply inverse_derivative
  simp_rw [e]
  have h := (hasDerivAt_const r M).sub ((hasDerivAt_id' r).smul_const D)
  rw [one_smul,zero_sub] at h
  exact h

theorem differentiable_solve (ha : 0 ≤ a) (A B : Path a (Op E)) (r : ℝ) (x : E) :
    HasDerivAt (fun q => solve ha (stage A B q) x)
      (variation ha (stage A B r) B (solve ha (stage A B r) x)) r :=
  inv_shift (E:=Path a E) (fun s => inverse ha (stage A B s)) (residual ha A)
    (linPart ha B) r (Orbit.const (Seg a) x) (residual_stage ha A B)

end
end CoulombR3.Section3.Coordinates
