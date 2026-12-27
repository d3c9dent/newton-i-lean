import NewtonI.Statement.Density

/-! Transport at the paper's scale using the extended integral over all couplings. -/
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

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]

def atoms (z : Fin n → X) :=
  (n:ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma atoms_eq (hn : 0 < n) (z : Fin n → X) : atoms z = empirical hn z := by
  ext s hs
  have m : Measurable z := measurable_of_countable _
  rw [atoms,empirical,labels,Measure.map_apply m hs,smul_apply,smul_apply,sum_apply,
    Measure.count,Measure.sum_apply _ (m hs),tsum_fintype]
  simp only [Measure.dirac_apply' _ hs,Measure.dirac_apply' _ (m hs),indicator,mem_preimage]
  rfl

/-- No finiteness restriction in the infimum. -/
def infCost (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ π : Joint μ ν, ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π.P

def quadratic (μ ν : Measure X) := Real.sqrt (infCost μ ν).toReal

omit [BorelSpace X] [SecondCountableTopology X] in
lemma finite_plan {μ ν : Measure X} (h : 0 < W₂ μ ν) : (costs μ ν).Nonempty := by
  by_contra e
  rw [W₂,not_nonempty_iff_eq_empty.mp e,Real.sInf_empty,Real.sqrt_zero] at h
  exact lt_irrefl _ h

lemma infCost_eq {μ ν : Measure X} (h : 0 < W₂ μ ν) :
    infCost μ ν < ⊤ ∧ quadratic μ ν = W₂ μ ν := by
  have s := finite_plan h
  have bound (π : Joint μ ν) (q : Integrable cost π.P) :
      infCost μ ν ≤ ENNReal.ofReal (∫ z, cost z ∂π.P) := by
    rw [ofReal_integral_eq_lintegral_ofReal q (ae_of_all _ cost_nn)]
    exact iInf_le (fun g : Joint μ ν => ∫⁻ z, ENNReal.ofReal (cost z) ∂g.P) π
  obtain ⟨r,g,hg,_⟩ := s
  have fin := (bound g hg).trans_lt ENNReal.ofReal_lt_top
  refine ⟨fin,congrArg Real.sqrt (le_antisymm (le_csInf (finite_plan h) ?_) ?_)⟩
  · rintro x ⟨π,i,rfl⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (bound π i)).trans_eq
      (ENNReal.toReal_ofReal (integral_nonneg cost_nn))
  · refine (ENNReal.ofReal_le_iff_le_toReal fin.ne).mp (le_iInf ?_)
    intro π
    have j : Measurable (cost (X:=X)) := by unfold cost; fun_prop
    by_cases b : Integrable cost π.P
    · change _ ≤ ∫⁻ z, ENNReal.ofReal (cost z) ∂π.P
      rw [← ofReal_integral_eq_lintegral_ofReal b (ae_of_all _ cost_nn)]
      exact ENNReal.ofReal_le_ofReal (csInf_le ⟨0,costs_lower _ _⟩ ⟨π,b,rfl⟩)
    · have z : (∫⁻ z, ENNReal.ofReal (cost z) ∂π.P) = ⊤ :=
        not_lt_top_iff.mp fun l => b ⟨j.aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (ae_of_all _ cost_nn)).mpr l⟩
      exact le_top.trans_eq z.symm

def scale (n : ℕ) (c C : ℝ) (μ ν : Measure X) :=
  infCost μ ν < ⊤ ∧ c*(n:ℝ)^(-(1/6:ℝ)) ≤ quadratic μ ν ∧
    quadratic μ ν ≤ C*(n:ℝ)^(-(1/6:ℝ))

lemma distance_at_scale (hn : 0 < n) (hc : 0 < c) {μ : Measure X} {z : Fin n → X}
    (a : AtScale c C n (empirical hn z) μ) : scale n c C (atoms z) μ := by
  obtain ⟨b,e⟩ := infCost_eq ((mul_pos hc (width_pos hn)).trans_le a.1)
  rw [atoms_eq hn]
  exact ⟨b,a.1.trans e.ge,e.le.trans a.2⟩

end
end NewtonI.Statement


