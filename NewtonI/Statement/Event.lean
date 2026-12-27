import NewtonI.Statement.Energy
import NewtonI.Statement.Transport
import NewtonI.Extreme.Events

/-! Simultaneous estimates on one sample, with each time supremum inside the label sum. -/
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

open Extreme

def labelError (Φ : ℝ → PhasePoint → PhasePoint) (T : ℝ) (x : State n) :=
  (∑ i, (⨆ t : Icc (0:ℝ) T,
    (‖(evolve t x i).1 - (Φ t (x i)).1‖ + ‖(evolve t x i).2 - (Φ t (x i)).2‖)) ^ 2) / n

lemma label_eq (B : NewtonBackground) (hn : 0 < n) (x : State n)
    (h : ENNReal.ofReal B.T < lifetime x) : labelError B.Φ B.T x = B.labelMean hn x := by
  unfold labelError NewtonBackground.labelMean
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [NewtonBackground.err,ContinuousMap.norm_eq_iSup_norm]
  simp only [B.err_eval hn ((lifetime_gt_iff hn B.hT.le).mp h) i,
    Real.norm_of_nonneg (phaseError_nonneg _ _)]
  rfl

def OneSample (f₀ : PhasePoint → ℝ) (f : ℝ → PhasePoint → ℝ)
    (Φ : ℝ → PhasePoint → PhasePoint) (χ : PhasePoint → NewtonI.Path T)
    (c C ε : ℝ) (hn : 0 < n) (x : State n) : Prop :=
  ENNReal.ofReal T < lifetime x ∧ motion T x ∧
  labelError Φ T x ≤ (n:ℝ)^(-1+ε) ∧
  scale n c C (atoms (paths hn T x)) ((phaseDensity f₀).map χ) ∧
  0 < pmin T x ∧ ((n:ℝ)*pmin T x)⁻¹ + (vmax T x)^2 ≤ (n:ℝ)^ε ∧
  ∀ t ∈ Icc 0 T,
    scale n c C (atoms (euclidean ∘ evolve t x)) ((phaseDensity (f t)).map euclidean) ∧
    |kinN (evolve t x) - kinLimit (f t)| + |potN (evolve t x) - potLimit (f t)| ≤
      (n:ℝ)^(-(1/2)+ε)

lemma on_event (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (hn : 0 < n) (hn₂ : 2 ≤ n) (hc : 0 < c) (x : State n) :
    let B := I.ref ht hT
    ENNReal.ofReal T < lifetime x → B.labelMean hn x ≤ (n:ℝ)^(-1+ε) →
    AtScale c C n (empirical hn (paths hn T x)) B.pathMeasure →
    ((n:ℝ)*pmin T x)⁻¹ + (vmax T x)^2 ≤ (n:ℝ)^ε →
    (∀ t ∈ Icc 0 T,
      AtScale c C n (empirical hn (euclidean ∘ evolve t x)) (B.euclideanLaw t) ∧
      |kinetic (evolve t x) - B.kin t| + |potential (evolve t x) - B.pot t| ≤
        (n:ℝ)^(-(1/2)+ε)) →
    OneSample I.p I.full.f B.Φ B.path c C ε hn x := by
  intro B alive a b u v
  refine ⟨alive,continues hn x alive,(label_eq B hn x alive).le.trans a,?_,
    pmin_pos hn₂ ht.le ((lifetime_gt_iff hn ht.le).mp alive),u,?_⟩
  · have e : (phaseDensity I.p).map B.path = B.pathMeasure :=
      (I.ref_pathMeasure ht hT).symm
    rw [e]
    exact distance_at_scale hn hc b
  intro t ht'
  have q : B.f t = I.full.f t := I.background_eq ht hT t ht'
  rw [← q,← kinetic_eq,← potential_eq,← kinetic_limit B ht',← (potential_limit B ht').2]
  exact ⟨distance_at_scale hn hc (v t ht').1,(v t ht').2⟩

end
end NewtonI.Statement
