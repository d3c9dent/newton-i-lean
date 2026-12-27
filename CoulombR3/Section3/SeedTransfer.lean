import CoulombR3.Section3.SeedTransport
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

def average (q : Branch H) (μ : Sym2 (Fin n) → Measure ℝ) (w : Pins.Times n → ℝ≥0∞)
    (v : TreeVolume.Times q) :=
  ∫⁻ t, w (stitch q (v,t)) ∂probabilities q μ

namespace Seat
variable (p₁ : Seat a)
def RelationAt (P : GroupSystem n) (v : TreeVolume.Times a.q)
    (z : Phases (Ed a.q) × PhasePoint) :=
  Related a.turn a.origin p₁.use v (scene a.q a.i v (p₁.u v) a.F a.S)
    (TreeVolume.radius r H a.mode) P z

/-- A time replacement is tested before projecting the sample: its weight may
involve all omitted times. The comparison uses the actual tree time laws. -/
def Transfer (B : ExtendedBackground) (U : Pins.Calibration) (bM d Z A : ℝ) (k b : ℕ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (T : Set (Pins.Times n))
    (b₂ : ℝ≥0∞) (G₀ : Config (Core a.q a.J) → ℝ≥0∞) :=
  let μ := clocks B A hn hc
  let π := Measure.pi (μ ∘ label a.q)
  ∃ w : Pins.Times n → ℝ≥0∞,
    (∫⁻ v, rawCost a.q a.J B A hn hc T b₂ v ∂π) ≤ (∫⁻ v, average a.q μ w v ∂π) ∧
    ∀ t, w t ≠ 0 →
      p₁.Lives B U bM d Z A k b hn hc t ∧
      ∀ z, p₁.RelationAt P (project a.q t) z →
        average a.q μ w (project a.q t) ≤ G₀ (focus a.J (TreeVolume.pack (project a.q t) z))

theorem unchanged {p₁ : Seat a} (m : MeasurableSet T)
    (live : ∀ t ∈ T, p₁.Lives B U bM d Z A k b hn hc t)
    (major : ∀ t ∈ T, ∀ z, p₁.RelationAt P (project a.q t) z →
      rawCost a.q a.J B A hn hc T b₂ (project a.q t) ≤
        G₀ (focus a.J (TreeVolume.pack (project a.q t) z))) :
    p₁.Transfer B U bM d Z A k b hn hc T b₂ G₀ := by
  let C := ENNReal.ofReal (inverseTree a.q a.J (weights B A hn hc)) * min b₂ 1
  let w := T.indicator (fun _ => C)
  have eq : average a.q (clocks B A hn hc) w = rawCost a.q a.J B A hn hc T b₂ := by
    funext v
    let S := {t | stitch a.q (v,t) ∈ T}
    have ms : MeasurableSet S := m.preimage
      ((stitch_meas a.q).comp (measurable_const.prodMk measurable_id))
    have e : (fun t => w (stitch a.q (v,t))) = S.indicator (fun _ => C) := rfl
    rw [average,e,lintegral_indicator ms,setLIntegral_const]; rfl
  refine ⟨w,by rw [eq],?_⟩
  intro t h
  have u : t ∈ T := by_contra fun r => h (Set.indicator_of_notMem r _)
  refine ⟨live _ u,?_⟩
  rw [eq]
  exact major t u
end Seat

end
end CoulombR3.Section3.Specification
