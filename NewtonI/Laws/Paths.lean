import NewtonI.Laws.TV

/-! Newton-I, §9.3. Measurable maps for the original coupling.
We use the Borel σ-algebra on continuous paths with the uniform Euclidean
norm. The zero extension is used internally only. Every failed label in
the laws is sent to the isolated cemetery state. -/
open MeasureTheory Set Filter Function
open scoped ENNReal Classical
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

abbrev Path (T : ℝ) := C(Icc (0:ℝ) T, Phase)

namespace NewtonBackground
variable (B : NewtonBackground)

def path (z : PhasePoint) : Path B.T where
  toFun t := euclidean (B.Φ t z)
  continuous_toFun := euclidean.continuous.comp (continuousOn_iff_continuous_domRestrict.mp
    ((B.hΦ_cont_pos z).prodMk (B.hΦ_cont_vel z)))

theorem path_measurable : Measurable B.path :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    euclidean.continuous.measurable.comp (B.hΦ_meas t)

theorem path_initial (z : PhasePoint) :
    euclidean.symm (B.path z ⟨0,le_rfl,B.hT.le⟩) = z := by
  change euclidean.symm (euclidean (B.Φ 0 z)) = z
  rw [ContinuousLinearEquiv.symm_apply_apply, B.Phi_zero]

def pathMeasure : Measure (Path B.T) := (phaseDensity (B.f 0)).map B.path

instance pathMeasure_prob : IsProbabilityMeasure B.pathMeasure := by
  have := B.hf_prob 0 ⟨le_rfl,B.hT.le⟩
  exact prob_image B.path_measurable

def referenceLaw (k : ℕ) := product (live B.pathMeasure) k
instance referenceLaw_prob (k) : IsProbabilityMeasure (B.referenceLaw k) := prob_product _ _

end NewtonBackground

variable {n k : ℕ} {T : ℝ}

namespace Particles

def path (hn : 0 < n) (T : ℝ) (i : Fin n) (x : State n) : Path T :=
  if h : x ∈ domain T then
    ⟨fun t => euclidean (evolve t x i),by
      have hcont : ContinuousOn (fun t => evolve t x) (Icc 0 T) :=
        h.choose_spec.cont.congr (fun _ ht => h.choose_spec.evolve_eq hn ht)
      exact euclidean.continuous.comp ((continuous_apply i).comp
        (continuousOn_iff_continuous_domRestrict.mp hcont))⟩
  else 0

theorem path_eval (hn : 0 < n) (i : Fin n) {x : State n} (h : x ∈ domain T)
    (t : Icc 0 T) : path hn T i x t = euclidean (evolve t x i) := by
  simp [path,h]

theorem path_measurable (hn : 0 < n) (ht : 0 ≤ T) (i : Fin n) :
    Measurable (path hn T i) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  have he (x : State n) : path hn T i x t =
      if x ∈ domain T then euclidean (evolve t x i) else 0 := by
    by_cases h : x ∈ domain T <;> simp [path,h]
  simp_rw [he]
  exact Measurable.ite (open_domain hn ht).measurableSet
    (euclidean.continuous.measurable.comp ((measurable_pi_apply i).comp
      (measurable_evolve hn t.property.1))) measurable_const

/-- All failures are recorded, even at exceptional initial conditions. -/
def observe {X : Type*} (T : ℝ) (f : State n → Fin n → X) (hk : k ≤ n)
    (x : State n) (i : Fin k) : Killed X :=
  if x ∈ domain T then Sum.inl (f x (i.castLE hk)) else Sum.inr ()

theorem measurable_observe {X : Type*} [MeasurableSpace X]
    (hn : 0 < n) (ht : 0 ≤ T) {f : State n → Fin n → X}
    (hf : Measurable f) (hk : k ≤ n) : Measurable (observe T f hk) :=
  Measurable.of_eval fun i => Measurable.ite (open_domain hn ht).measurableSet
    (measurable_inl.comp ((measurable_pi_apply (i.castLE hk)).comp hf)) measurable_const

def paths (hn : 0 < n) (T : ℝ) (x : State n) (i : Fin n) := path hn T i x
theorem paths_measurable (hn : 0 < n) (ht : 0 ≤ T) : Measurable (paths hn T) :=
  Measurable.of_eval fun i => path_measurable hn ht i

end Particles

namespace VP.Picard.Initial
variable (I : Initial)

def pathLaw (hn : 0 < n) (_ht : 0 ≤ T) (hk : k ≤ n) :=
  (I.iid n).map (observe T (paths hn T) hk)
def timeLaw (_hn : 0 < n) (_ht : 0 ≤ T) (hk : k ≤ n) :=
  (I.iid n).map (observe T (evolve T) hk)

instance prob_pathLaw (hn : 0 < n) (ht : 0 ≤ T) (hk : k ≤ n) :
    IsProbabilityMeasure (I.pathLaw hn ht hk) :=
  prob_image (measurable_observe hn ht (paths_measurable hn ht) hk)
instance prob_timeLaw (hn : 0 < n) (ht : 0 ≤ T) (hk : k ≤ n) :
    IsProbabilityMeasure (I.timeLaw hn ht hk) :=
  prob_image (measurable_observe hn ht (measurable_evolve hn ht) hk)

def ref (ht : 0 < T) (hT : T ≤ I.T₀) := (I.background ht hT).toNewtonBackground

theorem ref_pathMeasure (ht : 0 < T) (hT : T ≤ I.T₀) :
    (I.ref ht hT).pathMeasure = I.μ.map (I.ref ht hT).path := by
  unfold NewtonBackground.pathMeasure μ
  rw [show (I.ref ht hT).f 0 = I.p from I.background_zero ht hT]

end VP.Picard.Initial
end
end NewtonI
