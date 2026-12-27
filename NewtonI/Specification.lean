import Mathlib

/-!
# An independent statement of Theorem A

This file imports only Mathlib. All observables, including the particle flow
up to its lifetime, are defined below. The proof connecting the development
to this statement is in NewtonI.SpecificationProof.
-/
open MeasureTheory Function Set Filter
open scoped Classical ContDiff ENNReal Topology BoundedContinuousFunction
namespace NewtonI.Specification
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3800

variable {n k : ℕ} {T t c C ε : ℝ}

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Space × Space
abbrev MetricPhase := WithLp 2 Phase
def embed : Phase ≃L[ℝ] MetricPhase :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm
abbrev State (n : ℕ) := Fin n → Phase
abbrev Path (T : ℝ) := C(Icc (0:ℝ) T, MetricPhase)

def density (g : Phase → ℝ) : Measure Phase :=
  volume.withDensity (fun z => ENNReal.ofReal (g z))
def iid (g : Phase → ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => density g)

/-- The support speed and derivative norm use Euclidean metrics. -/
def window (g : Phase → ℝ) :=
  let V := ⨆ z : tsupport g, ‖z.val.2‖
  let F := ⨆ z, |g z|
  let D := ⨆ z, ‖(fderiv ℝ g z).comp embed.symm.toContinuousLinearMap‖
  let A := 4/3 * Real.pi * (V+1)^3
  let M := 1 + 4*Real.pi*A*F
  let H := 2 + 4*Real.pi*A*F + 8*Real.pi*A*D
  min (1/(2*M)) (min (Real.log 2 / (2*(1+H))) (1/(8*Real.sqrt H)))

/-! ## Motion, maximal lifetime and observables -/

def K (r : Space) := (‖r‖^3)⁻¹ • r

def vectorField (x : State n) : State n := fun i =>
  ((x i).2, -(1/(n:ℝ)) • ∑ j ∈ Finset.univ.erase i, K ((x i).1 - (x j).1))

def regular (x : State n) (S : ℝ) (z : ℝ → State n) :=
  z 0 = x ∧ (∀ s ∈ Icc 0 S, HasDerivAt z (vectorField (z s)) s) ∧
  ∀ s ∈ Icc 0 S, ∀ i j, i ≠ j → 0 < ‖(z s i).1 - (z s j).1‖

def lifetime (x : State n) : ℝ≥0∞ :=
  ⨆ s : {s : ℝ // 0 ≤ s ∧ ∃ z, regular x s z}, ENNReal.ofReal s.val

/-- Only the values before failure enter the observations. -/
def atTime (t : ℝ) (x : State n) : State n :=
  if h : ∃ z, regular x t z then h.choose t else 0

def paths (T : ℝ) (x : State n) (i : Fin n) : Path T :=
  if h : ∃ z, regular x T z then
    ⟨fun t => embed (h.choose t i), by
      have a : ContinuousOn h.choose (Icc 0 T) := fun t ht =>
        (h.choose_spec.2.1 t ht).continuousAt.continuousWithinAt
      exact embed.continuous.comp ((continuous_apply i).comp
        (continuousOn_iff_continuous_domRestrict.mp a))⟩
  else 0

/-- Values for overlapping intervals agree for every regular trajectory.
The lifetime is zero exactly at initial coincidences. -/
def PhysicalFlow : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : State n,
    (lifetime x = 0 ↔ ∃ i j, i ≠ j ∧ (x i).1 = (x j).1) ∧
    ∀ T : ℝ, 0 ≤ T →
      (ENNReal.ofReal T < lifetime x ↔ ∃ S > T, ∃ z, regular x S z) ∧
      (∀ z, regular x T z → ∀ t ∈ Icc 0 T, atTime t x = z t) ∧
      (ENNReal.ofReal T < lifetime x →
        ∀ i, ∀ t : Icc 0 T, paths T x i t = embed (atTime t x i)) ∧
      Measurable (atTime (n:=n) T) ∧ Measurable (paths (n:=n) T)

def pmin (T : ℝ) (x : State n) : ℝ :=
  sInf {r | ∃ i j, i ≠ j ∧ ∃ t ∈ Icc 0 T, ‖(atTime t x i).1 - (atTime t x j).1‖ = r}
def vmax (T : ℝ) (x : State n) : ℝ :=
  sSup {v | ∃ i, ∃ t ∈ Icc 0 T, ‖(atTime t x i).2‖ = v}

def kin (x : State n) := (∑ i, ‖(x i).2‖^2) / (2*n)
def pot (x : State n) :=
  (∑ ij : {p : Fin n × Fin n // p.1 < p.2}, ‖(x ij.val.1).1 - (x ij.val.2).1‖⁻¹) /
    (n:ℝ)^2

/-! ## Continuum flow -/

def spatial (g : Phase → ℝ) (x : Space) := ∫ v, g (x,v)
def field (g : Phase → ℝ) (x : Space) := -(∫ y, spatial g y • K (x-y))
def kinetic (g : Phase → ℝ) := (1/2:ℝ) * ∫ z : Phase, ‖z.2‖^2 * g z
def potential (g : Phase → ℝ) :=
  (1/2:ℝ) * ∫ p : Space × Space, spatial g p.1 * spatial g p.2 / ‖p.1-p.2‖

/-- Uniform support and finiteness of the actual integrals, including the
velocity marginal at every spatial point. -/
def FiniteObservables (g : Phase → ℝ) (T : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  (∀ n, IsProbabilityMeasure (iid g n)) ∧
  ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 T,
    (∀ z, f t z ≠ 0 → ‖z.1‖ + ‖z.2‖ ≤ R) ∧
    IsProbabilityMeasure (density (f t)) ∧ Integrable (f t) ∧
    (∀ x, Integrable (fun v => f t (x,v))) ∧
    Integrable (fun z : Phase => ‖z.2‖^2 * f t z) ∧
    Integrable (fun p : Space × Space =>
      spatial (f t) p.1 * spatial (f t) p.2 / ‖p.1-p.2‖)

def Vlasov (f₀ : Phase → ℝ) (T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → Phase → Phase) (χ : Phase → Path T) : Prop :=
  f 0 = f₀ ∧ ContDiffOn ℝ ∞ (uncurry f) (Icc 0 T ×ˢ univ) ∧
  (∀ t ∈ Icc 0 T, (∀ z, 0 ≤ f t z) ∧ (∫ z, f t z) = 1) ∧
  (∀ t ∈ Icc 0 T, ∀ x : Space, Integrable (fun y => spatial (f t) y • K (x-y))) ∧
  (∀ t ∈ Ioo 0 T, ∀ z, fderiv ℝ (uncurry f) (t,z) (1,z.2,field (f t) z.1) = 0) ∧
  (∀ z, Φ 0 z = z) ∧
  (∀ t ∈ Icc 0 T, ∀ z, HasDerivWithinAt (fun s => (Φ s z).1) (Φ t z).2 (Icc 0 T) t) ∧
  (∀ t ∈ Icc 0 T, ∀ z,
    HasDerivWithinAt (fun s => (Φ s z).2) (field (f t) (Φ t z).1) (Icc 0 T) t) ∧
  (∀ t ∈ Icc 0 T, MeasurePreserving (Φ t) (density f₀) (density (f t))) ∧
  (∀ z, ∀ t : Icc 0 T, χ z t = embed (Φ t z)) ∧ Measurable χ

/-! ## Transport, errors and events -/

def empirical {X : Type} [MeasurableSpace X] (a : Fin n → X) :=
  (n:ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (a i)

/-- The infimum ranges over every coupling, with no integrability restriction. -/
def wCost {X : Type} [MetricSpace X] [MeasurableSpace X] (μ ν : Measure X) :=
  ⨅ π : {π : Measure (X × X) // π.map Prod.fst = μ ∧ π.map Prod.snd = ν},
    ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π.val

def W₂ {X : Type} [MetricSpace X] [MeasurableSpace X] (μ ν : Measure X) :=
  Real.sqrt (wCost μ ν).toReal

def twoSided {X : Type} [MetricSpace X] [MeasurableSpace X]
    (n : ℕ) (c C : ℝ) (μ ν : Measure X) :=
  wCost μ ν < ⊤ ∧ c*(n:ℝ)^(-(1/6:ℝ)) ≤ W₂ μ ν ∧ W₂ μ ν ≤ C*(n:ℝ)^(-(1/6:ℝ))

def labelError (Φ : ℝ → Phase → Phase) (T : ℝ) (x : State n) :=
  (∑ i, (⨆ t : Icc (0:ℝ) T,
    (‖(atTime t x i).1 - (Φ t (x i)).1‖ + ‖(atTime t x i).2 - (Φ t (x i)).2‖)) ^ 2) / n

def simultaneous (g : Phase → ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → Phase → Phase) (χ : Phase → Path T) (c C ε : ℝ) (x : State n) :=
  ENNReal.ofReal T < lifetime x ∧ labelError Φ T x ≤ (n:ℝ)^(-1+ε) ∧
  twoSided n c C (empirical (paths T x)) ((density g).map χ) ∧
  0 < pmin T x ∧ ((n:ℝ)*pmin T x)⁻¹ + (vmax T x)^2 ≤ (n:ℝ)^ε ∧
  ∀ t ∈ Icc 0 T,
    twoSided n c C (empirical (embed ∘ atTime t x)) ((density (f t)).map embed) ∧
    |kin (atTime t x) - kinetic (f t)| + |pot (atTime t x) - potential (f t)| ≤
      (n:ℝ)^(-(1/2)+ε)

def failure (n : ℕ) (T : ℝ) := {x : State n | lifetime x ≤ ENNReal.ofReal T}
def peakEvent (n : ℕ) (T z : ℝ) :=
  {x : State n | ENNReal.ofReal T < lifetime x ∧
    (z < ((n:ℝ)*pmin T x)⁻¹ ∨ z < (vmax T x)^2)}

/-! ## Observed laws and trajectory convergence -/

def tv {X : Type} [MeasurableSpace X] (μ ν : Measure X) :=
  ⨆ B : {B : Set X // MeasurableSet B}, |μ.real B - ν.real B|

def observed {X : Type} [MeasurableSpace X] (g : Phase → ℝ) (t : ℝ) (hk : k ≤ n)
    (a : State n → Fin n → X) :=
  (iid g n).map (fun x i => if ENNReal.ofReal t < lifetime x
    then Sum.inl (a x (Fin.castLE hk i)) else Sum.inr ())

def productLaw {X : Type} [MeasurableSpace X] (μ : Measure X) (k : ℕ) :=
  Measure.pi (fun _ : Fin k => μ.map (Sum.inl : X → X ⊕ Unit))

def timeTV (g : Phase → ℝ) (f : ℝ → Phase → ℝ) (T : ℝ) (hk : k ≤ n) :=
  ⨆ t : Icc (0:ℝ) T, tv (observed g t hk (atTime t)) (productLaw (density (f t)) k)

/-- Values at n < k do not affect the limits. -/
def probabilityOfError (g : Phase → ℝ) (χ : Phase → Path T) (k : ℕ) (r : ℝ) (n : ℕ) :=
  if h : 0 < n ∧ k ≤ n then
    (iid g n).real {x | lifetime x ≤ ENNReal.ofReal T ∨
      ∃ i : Fin k, r ≤ dist (paths T x (Fin.castLE h.2 i)) (χ (x (Fin.castLE h.2 i)))}
  else 1

def trajectories (g : Phase → ℝ) (χ : Phase → Path T) (k : ℕ) :=
  let Q := productLaw ((density g).map χ) k
  (∀ n : ℕ, ∀ hk : k ≤ n, (iid g n).map (fun x i =>
    (Sum.inl (χ (x (Fin.castLE hk i))) : Path T ⊕ Unit)) = Q) ∧
  (∀ r > 0, Tendsto (probabilityOfError g χ k r) atTop (𝓝 0)) ∧
  (∀ φ : (Fin k → Path T ⊕ Unit) →ᵇ ℝ,
    Tendsto (fun n : ℕ => if h : 0 < n ∧ k ≤ n then
      ∫ y, φ y ∂observed g T h.2 (paths T) else 0) atTop (𝓝 (∫ y, φ y ∂Q))) ∧
  ∀ n : ℕ, 2 ≤ n → ∀ hk : k ≤ n, tv (observed g T hk (paths T)) Q = 1

/-- One threshold works simultaneously for the event, all label counts and
every tail level. The limiting solution is chosen before T. -/
def TheoremA : Prop :=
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
          IsClosed (failure n T) ∧ IsOpen (peakEvent n T z) ∧
          Disjoint (failure n T) (peakEvent n T z) ∧
          (iid g n).real (failure n T) + (iid g n).real (peakEvent n T z) ≤
            C*(n:ℝ)^(-d) + C/z) ∧
      ∀ k : ℕ, 1 ≤ k → trajectories g χ k

end
end NewtonI.Specification
