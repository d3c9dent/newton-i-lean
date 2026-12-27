import NewtonI.Energy.Characteristics

/-! Inputs of Theorem A in terms of ordinary densities and Euclidean derivatives. -/
open Set Filter Function MeasureTheory
open scoped Classical ContDiff ENNReal Topology
namespace NewtonI.Statement
open CoulombR3.Section1 Particles Transport VP.Picard
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3200
variable {T t ε c C d : ℝ} {n k : ℕ}

lemma probability {f : PhasePoint → ℝ} (nn : ∀ z, 0 ≤ f z)
    (mass : (∫ z, f z) = 1) : IsProbabilityMeasure (phaseDensity f) := by
  have hi := Integrable.of_integral_ne_zero (by rw [mass]; norm_num : (∫ z, f z) ≠ 0)
  constructor
  rw [phaseDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall nn),mass,ENNReal.ofReal_one]

lemma pointwise {f : PhasePoint → ℝ} (smooth : ContDiff ℝ ∞ f)
    (h : ∀ᵐ z ∂volume, 0 ≤ f z) : ∀ z, 0 ≤ f z := by
  intro z
  by_contra! neg
  have op : IsOpen {w | f w < 0} := isOpen_lt smooth.continuous continuous_const
  have zero : volume {w | f w < 0} = 0 := by simpa only [not_le] using ae_iff.mp h
  exact (op.measure_pos volume ⟨z,neg⟩).ne' zero

/-- The largest velocity norm on the closed support. -/
def maxSpeed (f : PhasePoint → ℝ) :=
  ⨆ z : tsupport f, ‖z.val.2‖

lemma maxSpeed_eq (I : Initial) : maxSpeed I.p = I.V₀ := by
  obtain ⟨z,hz⟩ := I.exists_pos
  have nz : Nonempty (support I.p) := ⟨⟨z,hz.ne'⟩⟩
  have nt : Nonempty (tsupport I.p) := ⟨⟨z,subset_tsupport _ hz.ne'⟩⟩
  have bd : tsupport I.p ⊆ {w : PhasePoint | ‖w.2‖ ≤ I.V₀} :=
    closure_minimal (fun w hw => I.speed_le w hw)
      (isClosed_le continuous_snd.norm continuous_const)
  apply le_antisymm (ciSup_le fun w => bd w.property)
  apply ciSup_le
  intro w
  exact le_ciSup (f:=fun y : tsupport I.p => ‖y.val.2‖)
    ⟨I.V₀,forall_mem_range.mpr fun y => bd y.property⟩ ⟨w,subset_tsupport _ w.property⟩

/-- Formula (C). The operator norm defining D acts on Euclidean six-space. -/
def window (f : PhasePoint → ℝ) :=
  let F := ⨆ z, |f z|
  let D := ⨆ z, ‖(fderiv ℝ f z).comp euclidean.symm.toContinuousLinearMap‖
  let A := 4 / 3 * Real.pi * (maxSpeed f + 1)^3
  let M := 1 + 4*Real.pi*A*F
  let H := 2 + 4*Real.pi*A*F + 8*Real.pi*A*D
  min (1/(2*M)) (min (Real.log 2 / (2*(1+H))) (1/(8*Real.sqrt H)))

lemma window_eq (I : Initial) : window I.p = I.T₀ := by
  unfold window
  simp only [abs_of_nonneg (I.nn _),maxSpeed_eq I]
  rfl

def sample (f : PhasePoint → ℝ) (n : ℕ) : Measure (State n) :=
  Measure.pi (fun _ : Fin n => volume.withDensity (fun z => ENNReal.ofReal (f z)))

lemma sample_eq (I : Initial) (n : ℕ) : sample I.p n = I.iid n := rfl

end
end NewtonI.Statement
