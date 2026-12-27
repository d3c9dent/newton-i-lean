import NewtonI.Specification

/-!
# Fixed labels in the revised Theorem A and the proposition on total variation

These statements use only the original definitions over Mathlib. The particle
counts in both limits belong to the ordered set of natural numbers at least k.
There is no convention for the value of either sequence at smaller counts.
-/
open MeasureTheory Filter Set
open scoped Classical ENNReal ContDiff Topology BoundedContinuousFunction

namespace NewtonI.Specification.Review
open NewtonI.Specification
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3800

/-- The labelled reference paths have product law under the original coupling.
The probability counts failure by T. Weak convergence uses every bounded
continuous test, with an isolated cemetery state for each label. -/
def FixedLimits {T : ℝ} (g : Phase → ℝ) (χ : Phase → Path T) (k : ℕ) : Prop :=
  let Q := productLaw ((density g).map χ) k
  (∀ n : ℕ, ∀ hk : k ≤ n, (iid g n).map (fun x i =>
    (Sum.inl (χ (x (Fin.castLE hk i))) : Path T ⊕ Unit)) = Q) ∧
  (∀ r > 0, Tendsto (fun n : Ici k =>
    (iid g n.val).real {x | lifetime x ≤ ENNReal.ofReal T ∨
      ∃ i : Fin k, r ≤ dist (paths T x (Fin.castLE n.property i))
        (χ (x (Fin.castLE n.property i)))}) atTop (𝓝 0)) ∧
  (∀ φ : (Fin k → Path T ⊕ Unit) →ᵇ ℝ,
    Tendsto (fun n : Ici k => ∫ y, φ y ∂observed g T n.property (paths T))
      atTop (𝓝 (∫ y, φ y ∂Q)))

/-- The finite-count path singularity holds independently of the threshold
for the quantitative one-time estimate. -/
def FixedLabels {T : ℝ} (g : Phase → ℝ) (χ : Phase → Path T) (k : ℕ) : Prop :=
  FixedLimits g χ k ∧
  ∀ (n : ℕ) (hn : max 2 k ≤ n),
    tv (observed g T ((le_max_right 2 k).trans hn) (paths T))
      (productLaw ((density g).map χ) k) = 1

/-- The maximum in the tail event of part (iii) is taken on survival. -/
def maxPeak (n : ℕ) (T z : ℝ) :=
  {x : State n | ENNReal.ofReal T < lifetime x ∧
    z < max ((n:ℝ)*pmin T x)⁻¹ ((vmax T x)^2)}

/-- One threshold works simultaneously for the event, all label counts and
every tail level. The limiting solution is chosen before T. -/
def TheoremA_revised : Prop :=
  PhysicalFlow ∧
  ∀ g : Phase → ℝ, HasCompactSupport g → ContDiff ℝ ∞ g →
    (∀ᵐ z ∂volume, 0 ≤ g z) → (∫ z, g z) = 1 →
    0 < window g ∧
    ∃ f : ℝ → Phase → ℝ, ∀ T : ℝ, 0 < T → T ≤ window g →
    ∃ Φ : ℝ → Phase → Phase, ∃ χ : Phase → Path T, Vlasov g T f Φ χ ∧
    FiniteObservables g T f ∧
    ∀ ε : ℝ, 0 < ε → ε < 1/12 →
    ∃ c d C : ℝ, 0 < c ∧ 0 < d ∧ 0 < C ∧
      (∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ N₀,
        (∃ G : Set (State n), MeasurableSet G ∧
          (∀ (σ : Equiv.Perm (Fin n)) (x : State n), x ∘ σ ∈ G ↔ x ∈ G) ∧
          1 - C*(n:ℝ)^(-d) ≤ (iid g n).real G ∧
          ∀ x ∈ G, simultaneous g f Φ χ c C ε x) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ n,
          timeTV g f T hk ≤ C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-1/2+ε/2))) ∧
        ∀ z ≥ (1:ℝ),
          IsClosed (failure n T) ∧ IsOpen (maxPeak n T z) ∧
          Disjoint (failure n T) (maxPeak n T z) ∧
          (iid g n).real (failure n T) + (iid g n).real (maxPeak n T z) ≤
            C*(n:ℝ)^(-d) + C/z) ∧
      ∀ k : ℕ, 1 ≤ k → FixedLabels g χ k

/-- The one-time estimate uses a single threshold for all k. The two
path limits fix k first. The last assertion applies even below N₀. -/
def TVConclusion (g : Phase → ℝ) (f : ℝ → Phase → ℝ) {T : ℝ}
    (χ : Phase → Path T) (ε C d : ℝ) : Prop :=
  (∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ n,
    timeTV g f T hk ≤ C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-1/2+ε/2))) ∧
  (∀ k : ℕ, 1 ≤ k → FixedLimits g χ k) ∧
  ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → ∀ hk : k ≤ n,
    tv (observed g T hk (paths T)) (productLaw ((density g).map χ) k) = 1

/-- The revised proposition on one-time and path laws for the initial product
measure. The rate is proved from the density hypotheses. -/
def PropositionTV : Prop :=
  ∀ g : Phase → ℝ, HasCompactSupport g → ContDiff ℝ ∞ g →
    (∀ᵐ z ∂volume, 0 ≤ g z) → (∫ z, g z) = 1 →
    0 < window g ∧
    ∃ f : ℝ → Phase → ℝ, ∀ T : ℝ, 0 < T → T ≤ window g →
    ∃ Φ : ℝ → Phase → Phase, ∃ χ : Phase → Path T, Vlasov g T f Φ χ ∧
    FiniteObservables g T f ∧
    ∀ ε : ℝ, 0 < ε → ε < 1/12 →
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ TVConclusion g f χ ε C d

end
end NewtonI.Specification.Review
