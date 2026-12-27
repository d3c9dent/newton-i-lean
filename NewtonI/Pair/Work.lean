import NewtonI.Particles

/-! Newton-I, §1.2–1.3. Relative energy, angular momentum, virial and
the work identity with an additive primitive g. Both physical m=1/N
and binary-scale m=1 are covered, on arbitrary time sets. -/
open MeasureTheory Metric Set Filter Function
open scoped RealInnerProductSpace Topology
open CoulombR3.Section1
namespace NewtonI.Pair
noncomputable section
set_option maxHeartbeats 800000

def energy (m : ℝ) (y u : R3) := ‖u‖^2/2 - 2*m*‖y‖⁻¹
def angular (y u : R3) : Fin 3 → ℝ := crossProduct y.ofLp u.ofLp
def acceleration (m : ℝ) (y F : R3) := -(2*m) • coulombK y + F

lemma angular_apply (y u : R3) (i : Fin 3) :
    angular y u i = y (i+1) * u (i+2) - y (i+2) * u (i+1) := by
  fin_cases i <;> rfl

lemma K_inner {y : R3} (hy : 0 < ‖y‖) : ⟪y,coulombK y⟫ = ‖y‖⁻¹ := by
  rw [coulombK,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp

lemma angular_K (y : R3) : angular y (coulombK y) = 0 := by
  funext i
  rw [angular_apply,coulombK]
  simp only [PiLp.smul_apply,smul_eq_mul,Pi.zero_apply]
  ring

lemma angular_sq (y u : R3) :
    (∑ i, (angular y u i)^2) = ‖y‖^2 * ‖u‖^2 - ⟪y,u⟫^2 := by
  have hh (a b : R3) : ⟪a,b⟫ = a.ofLp ⬝ᵥ b.ofLp := by
    rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
    simp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,hh,hh,hh,pow_two,
    show (y.ofLp ⬝ᵥ u.ofLp) * (y.ofLp ⬝ᵥ u.ofLp) =
      (y.ofLp ⬝ᵥ u.ofLp) * (u.ofLp ⬝ᵥ y.ofLp) by rw [dotProduct_comm u.ofLp y.ofLp]]
  simpa only [angular,dotProduct,sq] using cross_dot_cross y.ofLp u.ofLp y.ofLp u.ofLp

variable {y u : ℝ → R3} {s : Set ℝ} {t m : ℝ} {g F d : R3}

lemma reciprocal (hy : HasDerivWithinAt y d s t) (hr : 0 < ‖y t‖) :
    HasDerivWithinAt (fun w => ‖y w‖⁻¹) (-⟪d,coulombK (y t)⟫) s t := by
  have h := hy.norm_sq.sqrt (ne_of_gt (pow_pos hr 2))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine (h.inv hr.ne').congr_deriv ?_
  rw [coulombK,real_inner_smul_right,real_inner_comm d]
  field_simp

lemma angular_deriv {b : R3} (hy : HasDerivWithinAt y d s t)
    (hu : HasDerivWithinAt u b s t) :
    HasDerivWithinAt (fun w => angular (y w) (u w))
      (angular d (u t) + angular (y t) b) s t := by
  have h (a : ℝ → R3) (v : R3) (ha : HasDerivWithinAt a v s t) (i : Fin 3) :
      HasDerivWithinAt (fun w => a w i) (v i) s t :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t ha
  apply hasDerivWithinAt_pi.mpr
  intro i
  simp only [Pi.add_apply,angular_apply]
  refine (((h _ _ hy (i+1)).mul (h _ _ hu (i+2))).sub
    ((h _ _ hy (i+2)).mul (h _ _ hu (i+1)))).congr_deriv ?_
  ring

/-- Equation (work) with the sign of the Newtonian attraction. -/
theorem work (hy : HasDerivWithinAt y (u t + g) s t)
    (hu : HasDerivWithinAt u (acceleration m (y t) F) s t) (hr : 0 < ‖y t‖) :
    HasDerivWithinAt (fun w => energy m (y w) (u w))
      (⟪u t,F⟫ + 2*m*⟪g,coulombK (y t)⟫) s t := by
  refine ((hu.norm_sq.div_const 2).sub ((reciprocal hy hr).const_mul (2*m))).congr_deriv ?_
  rw [acceleration,inner_add_right,real_inner_smul_right,inner_add_left]
  ring

theorem torque (hy : HasDerivWithinAt y (u t + g) s t)
    (hu : HasDerivWithinAt u (acceleration m (y t) F) s t) :
    HasDerivWithinAt (fun w => angular (y w) (u w))
      (angular g (u t) + angular (y t) F) s t := by
  refine (angular_deriv hy hu).congr_deriv ?_
  funext i
  simp only [Pi.add_apply,angular_apply,acceleration,coulombK,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul]
  ring

theorem virial (hy : HasDerivWithinAt y (u t + g) s t)
    (hu : HasDerivWithinAt u (acceleration m (y t) F) s t) (hr : 0 < ‖y t‖) :
    HasDerivWithinAt (fun w => ⟪y w,u w⟫)
      (2*energy m (y t) (u t) + 2*m*‖y t‖⁻¹ + ⟪y t,F⟫ + ⟪g,u t⟫) s t := by
  refine (hy.inner ℝ hu).congr_deriv ?_
  rw [acceleration,inner_add_right,real_inner_smul_right,K_inner hr,inner_add_left,
    real_inner_self_eq_norm_sq,energy]
  ring

theorem energy_deriv (hy : HasDerivWithinAt y (u t) s t)
    (hu : HasDerivWithinAt u (acceleration m (y t) F) s t) (hr : 0 < ‖y t‖) :
    HasDerivWithinAt (fun w => energy m (y w) (u w)) ⟪u t,F⟫ s t := by
  simpa using work (g:=0) (by simpa using hy) hu hr

theorem angular_deriv_external (hy : HasDerivWithinAt y (u t) s t)
    (hu : HasDerivWithinAt u (acceleration m (y t) F) s t) :
    HasDerivWithinAt (fun w => angular (y w) (u w)) (angular (y t) F) s t := by
  have hz : angular 0 (u t) = 0 := by funext i; simp [angular_apply]
  simpa [hz] using torque (g:=0) (by simpa using hy) hu

theorem virial_deriv (hy : HasDerivWithinAt y (u t) s t)
    (hu : HasDerivWithinAt u (acceleration m (y t) F) s t) (hr : 0 < ‖y t‖) :
    HasDerivWithinAt (fun w => ⟪y w,u w⟫)
      (2*energy m (y t) (u t) + 2*m*‖y t‖⁻¹ + ⟪y t,F⟫) s t := by
  simpa using virial (g:=0) (by simpa using hy) hu hr

end
end NewtonI.Pair
