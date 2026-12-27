import NewtonI.Statement.Density
import NewtonI.TV.Proposition

/-! The first k labels under the original law. The isolated state records failure of the entire system. -/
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

open scoped BoundedContinuousFunction

def observed {X : Type*} [MeasurableSpace X] (f₀ : PhasePoint → ℝ)
    (t : ℝ) (hk : k ≤ n) (g : State n → Fin n → X) :=
  (sample f₀ n).map (fun x i => if ENNReal.ofReal t < lifetime x
    then Sum.inl (g x (Fin.castLE hk i)) else Sum.inr ())

lemma observed_eq {X : Type*} [MeasurableSpace X] (I : Initial)
    (hn : 0 < n) (ht : 0 ≤ t) (hk : k ≤ n) (g : State n → Fin n → X) :
    observed I.p t hk g = (I.iid n).map (observe t g hk) := by
  unfold observed
  simp only [sample_eq,lifetime_gt_iff hn ht]
  rfl

def liveProduct {X : Type*} [MeasurableSpace X] (μ : Measure X) (k : ℕ) :=
  Measure.pi (fun _ : Fin k => μ.map (Sum.inl : X → X ⊕ Unit))

def timeTV (f₀ : PhasePoint → ℝ) (f : ℝ → PhasePoint → ℝ)
    (T : ℝ) (hk : k ≤ n) :=
  ⨆ t : Icc (0:ℝ) T,
    tv (observed f₀ t hk (evolve t)) (liveProduct (phaseDensity (f t)) k)

lemma timeTV_eq (I : Initial) (hn : 0 < n) (hk : k ≤ n) (T : ℝ) :
    timeTV I.p I.full.f T hk = I.marginalTV hn hk T := by
  unfold timeTV VP.Picard.Initial.marginalTV
  exact iSup_congr fun t => congrArg (fun μ =>
    tv μ (I.timeTarget t k)) (observed_eq I hn t.property.1 hk _)

def pathError (f₀ : PhasePoint → ℝ) (χ : PhasePoint → NewtonI.Path T)
    (k : ℕ) (r : ℝ) (n : ℕ) :=
  if h : 0 < n ∧ k ≤ n then
    (sample f₀ n).real {x | lifetime x ≤ ENNReal.ofReal T ∨ ∃ i : Fin k,
      r ≤ dist (paths h.1 T x (Fin.castLE h.2 i)) (χ (x (Fin.castLE h.2 i)))}
  else 1

def FixedPaths (f₀ : PhasePoint → ℝ) (χ : PhasePoint → NewtonI.Path T) (k : ℕ) : Prop :=
  let Q := liveProduct ((phaseDensity f₀).map χ) k
  (∀ n : ℕ, ∀ hk : k ≤ n,
    (sample f₀ n).map (fun x i => (Sum.inl (χ (x (Fin.castLE hk i))) :
      NewtonI.Path T ⊕ Unit)) = Q) ∧
  (∀ r > 0, Tendsto (pathError f₀ χ k r) atTop (𝓝 0)) ∧
  (∀ φ : (Fin k → Killed (NewtonI.Path T)) →ᵇ ℝ,
    Tendsto (fun n : ℕ => if h : 0 < n ∧ k ≤ n then
      ∫ y, φ y ∂observed f₀ T h.2 (paths h.1 T) else 0)
      atTop (𝓝 (∫ y, φ y ∂Q))) ∧
  ∀ n : ℕ, 2 ≤ n → ∀ hk : k ≤ n, ∀ hn : 0 < n,
    tv (observed f₀ T hk (paths hn T)) Q = 1

lemma fixed (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀) :
    let B := I.ref ht hT
    (∀ r > 0, Tendsto (B.pathFailure I.μ k r) atTop (𝓝 0)) →
    Tendsto (B.pathSequence I.μ k) atTop (𝓝 (B.target k)) →
    (∀ n : ℕ, 2 ≤ n → ∀ hk : k ≤ n, ∀ hn : 0 < n,
      tv (I.pathLaw hn ht.le hk) (B.referenceLaw k) = 1) →
    FixedPaths I.p B.path k := by
  intro B hf hw hs
  have eq : liveProduct ((phaseDensity I.p).map B.path) k = B.referenceLaw k := by
    rw [NewtonBackground.referenceLaw,show B.pathMeasure = (phaseDensity I.p).map B.path from
      I.ref_pathMeasure ht hT]
    rfl
  refine ⟨fun _ hk => B.original_coupling I.μ hk,?_,?_,?_⟩
  · intro r hr
    refine (hf r hr).congr' ?_
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop k] with n hn hk
    have h : 0 < n ∧ k ≤ n := ⟨hn,hk⟩
    rw [NewtonBackground.pathFailure,pathError,dite_eq_left h,dite_eq_left h]
    change (I.iid n).real _ = (I.iid n).real _
    congr 1
    ext x
    simp only [NewtonBackground.badPaths,mem_union,mem_compl_iff,mem_ofPred_eq,
      ← lifetime_gt_iff h.1 B.hT.le,not_lt]
  · intro φ
    rw [eq]
    have a := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw φ
    refine a.congr' ?_
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop k] with n hn hk
    have h : 0 < n ∧ k ≤ n := ⟨hn,hk⟩
    rw [dite_eq_left h,observed_eq I hn B.hT.le]
    unfold NewtonBackground.pathSequence
    erw [dite_eq_left h]
    rfl
  · intro n h hk hn
    rw [eq,observed_eq I hn B.hT.le]
    exact hs n h hk hn

end
end NewtonI.Statement

