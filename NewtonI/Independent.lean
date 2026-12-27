import NewtonI.TheoremA
import NewtonI.Statement.Event
import NewtonI.Statement.Laws

/-!
# Independent physical phases, unbundled version of Theorem A

The initial data are a smooth compactly supported function with unit
integral and nonnegativity almost everywhere. The same limiting density
works for every positive observation time in (C). The characteristic flow
is selected before the tolerance and the number of particles.
-/

open Set Filter Function MeasureTheory
open scoped Classical ContDiff ENNReal Topology
namespace NewtonI
open CoulombR3.Section1 Particles VP.Picard Extreme Statement
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3400

/-- All probability expressions in the last clause use disjoint Borel events. -/
theorem tail_events {n : ℕ} {T : ℝ} (hn : 2 ≤ n) (ht : 0 ≤ T) (z : ℝ) :
    let A := {x : State n | lifetime x ≤ ENNReal.ofReal T}
    let B := {x : State n | ENNReal.ofReal T < lifetime x ∧
      (z < ((n:ℝ)*pmin T x)⁻¹ ∨ z < (vmax T x)^2)}
    IsClosed A ∧ IsOpen B ∧ Disjoint A B := by
  intro A B
  have h : 0 < n := by omega
  have eq : A = (domain T)ᶜ := by
    ext x
    simp only [A,mem_compl_iff,mem_ofPred_eq,← lifetime_gt_iff h ht,not_lt]
  have e : B = high T z := by
    ext x
    simp only [B,mem_ofPred_eq,lifetime_gt_iff h ht,high,mem_inter_iff,inverse]
  exact ⟨eq.symm ▸ (open_domain h ht).isClosed_compl,e.symm ▸ high_open hn ht z,
    Set.disjoint_left.mpr fun _ a b => not_lt.mpr a b.1⟩

namespace Statement

/-- Uniform support and finiteness of the actual integrals, including the
velocity marginal at every spatial point. -/
def FiniteObservables (g : PhasePoint → ℝ) (T : ℝ) (f : ℝ → PhasePoint → ℝ) : Prop :=
  (∀ n, IsProbabilityMeasure (sample g n)) ∧
  ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 T,
    (∀ z, f t z ≠ 0 → ‖z.1‖ + ‖z.2‖ ≤ R) ∧
    IsProbabilityMeasure (phaseDensity (f t)) ∧ Integrable (f t) ∧
    (∀ x, Integrable (fun v => f t (x,v))) ∧
    Integrable (fun z : PhasePoint => ‖z.2‖^2 * f t z) ∧
    Integrable (fun p : R3 × R3 =>
      ρ (f t) p.1 * ρ (f t) p.2 / ‖p.1-p.2‖)

lemma finite_observables (I : Initial) {T : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀) :
    FiniteObservables I.p T I.full.f := by
  let B := I.ref ht hT
  refine ⟨fun n => I.iid_prob n,I.full.c₀,zero_lt_one.trans_le I.full.hc₀,?_⟩
  intro t h
  have h' : t ∈ Icc 0 I.T₀ := ⟨h.1,h.2.trans hT⟩
  have fcompact : HasCompactSupport (I.full.f t) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:PhasePoint) I.full.c₀)
      (fun z hz => mem_closedBall_zero_iff.mpr (I.full.jet.supp t h' z hz))
  have ke : Integrable (fun z : PhasePoint => ‖z.2‖^2 * I.full.f t z) := by
    refine ((continuous_snd.norm.pow 2).mul (I.full.jet.slice h')).integrable_of_hasCompactSupport ?_
    exact fcompact.mul_left
  refine ⟨I.full.support t h',?_,I.full.integrable_slice h',?_,ke,?_⟩
  · rw [← I.background_eq ht hT t h]
    exact B.hf_prob t h
  · rw [← I.background_eq ht hT t h]
    exact velocity_int B h
  · rw [← I.background_eq ht hT t h]
    exact (potential_limit B h).1

end Statement

/-- **Theorem A** with the phase density, time window and observable laws
specified directly. See `Statement.Continuum`, `Statement.OneSample` and
`Statement.FixedPaths` for the expanded equations and rates. -/
theorem independent_physical_phases (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (smooth : ContDiff ℝ ∞ f₀)
    (nonnegative : ∀ᵐ z ∂volume, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1) :
    0 < Statement.window f₀ ∧
    ∃ f : ℝ → PhasePoint → ℝ, ∀ T : ℝ, 0 < T → T ≤ Statement.window f₀ →
    ∃ Φ : ℝ → PhasePoint → PhasePoint, ∃ χ : PhasePoint → NewtonI.Path T,
      Continuum f₀ T f Φ χ ∧ FiniteObservables f₀ T f ∧
      ∀ ε : ℝ, 0 < ε → ε < 1/12 →
      ∃ c d C : ℝ, 0 < c ∧ 0 < d ∧ 0 < C ∧
        (∃ N₀ : ℕ, ∃ h₀ : 2 ≤ N₀, ∀ n : ℕ, ∀ hn : N₀ ≤ n,
          (∃ G : Set (State n), MeasurableSet G ∧ SymmetricEvent G ∧
            1 - C*(n:ℝ)^(-d) ≤ (sample f₀ n).real G ∧
            ∀ x ∈ G, OneSample f₀ f Φ χ c C ε (show 0 < n by omega) x) ∧
          (∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ n,
            timeTV f₀ f T hk ≤ C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-1/2+ε/2))) ∧
          ∀ z ≥ (1:ℝ),
            (sample f₀ n).real {x | lifetime x ≤ ENNReal.ofReal T} +
            (sample f₀ n).real {x | ENNReal.ofReal T < lifetime x ∧
              (z < ((n:ℝ)*pmin T x)⁻¹ ∨ z < (vmax T x)^2)} ≤ C*(n:ℝ)^(-d)+C/z) ∧
        ∀ k : ℕ, 1 ≤ k → FixedPaths f₀ χ k := by
  have nn := pointwise smooth nonnegative
  let I : Initial := ⟨f₀,compact,smooth,nn,probability nn mass⟩
  have e : Statement.window f₀ = I.T₀ := window_eq I
  refine ⟨I.T_pos.trans_eq e.symm,I.full.f,?_⟩
  intro T ht hu
  have hT := hu.trans_eq e
  let B := I.ref ht hT
  refine ⟨B.Φ,B.path,continuum I ht hT,finite_observables I ht hT,?_⟩
  intro ε he hε
  obtain ⟨c,d,C,hc,hd,hC,⟨N₀,h₀,a⟩,b,g⟩ := theorem_A I ht hT he hε
  refine ⟨c,d,C,hc,hd,hC,⟨N₀,h₀,?_⟩,fun k hk =>
    fixed I ht hT (b k).1 (b k).2 (fun n hn => g n k hn hk)⟩
  intro n hn
  have pos : 0 < n := by omega
  obtain ⟨⟨G,m,s,p,l⟩,q,r⟩ := a n hn pos
  refine ⟨⟨G,m,s,p,?_⟩,?_,r⟩
  · intro x hx
    obtain ⟨y,u,v,w,t⟩ := l x hx
    exact on_event I ht hT pos (h₀.trans hn) hc x y u v w t
  · intro k hk kn
    exact (timeTV_eq I pos kn T).le.trans (q k hk kn)

end
end NewtonI
