import NewtonI.Transport.Observable

/-! Uniform-in-time and path-space forms of (emprate). -/
open Set Function MeasureTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.NewtonBackground
open Transport Particles
noncomputable section
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4000

variable (B : NewtonBackground) {n : ℕ} {hn : 0 < n} {R : ℝ} {x : State n}
    {μ : Measure PhasePoint} [IsProbabilityMeasure μ]

def euclideanLaw (t : ℝ) := (phaseDensity (B.f t)).map euclidean
def transportBounds (hn : 0 < n) (R : ℝ) (x : State n) : Prop :=
  AtScale B.low (B.high R) n (empirical hn (paths hn B.T x)) B.pathMeasure ∧
    ∀ t ∈ Icc 0 B.T, AtScale B.low (B.high R) n
      (empirical hn (euclidean ∘ evolve t x)) (B.euclideanLaw t)

theorem uniform (hR : 1 ≤ R) (hμ : μ = phaseDensity (B.f 0))
    (q : Joint (labels hn) μ) (hi : Integrable (initialCost x) q.P)
    (hb : (∫ z, initialCost x z ∂q.P) ≤ planConstant R * width n^2)
    (hx : x ∈ B.good hn (width n^2)) : B.transportBounds hn R x := by
  constructor
  · have h₀ : (0:ℝ) ∈ Icc 0 B.T := ⟨le_rfl,B.hT.le⟩
    have hh := B.observable hR hμ q hi hb hx.2 (f:=id) LipschitzWith.id
      (read_lip ⟨0,h₀⟩) h₀ (fun y => euclidean.symm_apply_apply _)
    have he : B.pathMeasure = μ.map B.path := by rw [hμ]; rfl
    rw [he]
    exact hh
  intro t ht
  let s : Icc 0 B.T := ⟨t,ht⟩
  let f := fun p : Path B.T => p s
  have hh := B.observable hR hμ q hi hb hx.2 (eval_lip s) phase_project ht
    (fun _ => euclidean.symm_apply_apply _)
  have h₁ : f ∘ paths hn B.T x = euclidean ∘ evolve t x := by
    funext i
    exact path_eval hn i hx.1 s
  have h₂ : μ.map (f ∘ B.path) = B.euclideanLaw t := by
    change μ.map (euclidean ∘ B.Φ t) = (phaseDensity (B.f t)).map euclidean
    rw [← Measure.map_map euclidean.continuous.measurable (B.hΦ_meas t),hμ,B.hΦ_transport t ht]
  rw [← h₁,← h₂]
  exact hh

end
end NewtonI.NewtonBackground
