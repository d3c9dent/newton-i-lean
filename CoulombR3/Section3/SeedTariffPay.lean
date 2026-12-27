import CoulombR3.Section3.SeedTwoBills
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

variable {θ : ℝ} {D₁ : ℝ≥0∞} {r₁ : ℕ}
attribute [local irreducible] Coordinates.Range.g

variable {p₂ : Test a}
namespace Test
variable (p₂ : Test a) (O : Observation r B A D₀ Z M₀ n)
  (su : Setup r B U bM ε d Z D₀ A b₀ k (b+1) n K) (tab : Tables r B U A d bM n)
include su tab

theorem one (room : Room r ε θ) (pay : p₂.Costs B U A θ) (η : ℝ) :
    ∃ f : State n → ℝ≥0∞, Measurable f ∧
      (∫⁻ y, f y ∂samples B (Fin n)) ≤ offer r B Z A ε θ k b K ⟨H,a⟩ ∧
      ∀ᵐ y ∂samples B (Fin n), p₂.Pays O U bM d ε b₀ η k b y (f y) := by
  unfold offer
  split
  · unfold Route.tariff
    rcases le_total (a.fixedFee B Z A ε θ k b K) (a.blockFee B Z A ε k b) with m|m
    · rw [min_eq_left m]
      exact p₂.fixed O su tab room pay η
    rw [min_eq_right m]
    exact p₂.blocks O su tab η
  next l =>
    refine ⟨fun _ => 0,measurable_const,by simp,Eventually.of_forall ?_⟩
    rintro y z _ t b₂ h
    exact (l (a.limit (h.1.compatible tab.ap (O.good z)) su.dp su.du)).elim
end Test

end
end CoulombR3.Section3.Specification
