import CoulombR3.Section3.SeedIndex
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

variable {tree : q.tree.IsTree} {inside : x₀ ∈ J.verts}
    {C : ℝ} {L₀ : RoughSpatialField} {σ : Finset (Ed q)} {a₀ a₁ y₀ : H.verts}
    {data : RoughFieldData B.Tbar B.T}

variable {sub : (twig q J).IsTree} {root i₀ i₁ i₂ : J.verts} {G₁ : SimpleGraph J.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J.verts → RoughPin} {z₀ : PhasePoint}
open Kick

variable {x : J.verts}

variable {ν : Ed q → Measure RoughPin} {ν₁ : H.verts → Measure RoughPin}
variable (held : Held tree J) (away : Away o root.val)

def redirect (B : ExtendedBackground) (L : RoughSpatialField) (j : Diagram q J x)
    (p : J.verts → RoughPin) (s : ℝ) (z : PhasePoint) :=
  (L.flow (rootTime B s).property ((drive B j.tree x j.marks p).integrable x)).atPhase z 0

lemma redirect_mp (data : RoughFieldData B.Tbar B.T) (j : Diagram q J x)
    (p : J.verts → RoughPin) (s : ℝ) :
    MeasurePreserving (redirect B data.field j p s) volume volume := by
  apply data.field.flow_measurePreserving (rootTime B s).property (Kick.zero B)
    ((drive B j.tree x j.marks p).integrable x)
  intro t _ z u v
  by_cases h : t ∈ Icc 0 B.T
  · simpa [RoughFieldData.field,RoughFieldData.extend,h] using data.sym t h z u v
  simp [RoughFieldData.field,RoughFieldData.extend,h]

lemma redirect_now (cl : closed J σ) (m : Matches (flags σ)) (t : ∀ y, p₃ y = p₀ y.val) :
    redirect B L₀ (direct sub root (shrink J σ) i₀ i₁) p₃ s z₀ =
      image39 B L₀ (source tree root.val σ i₀.val i₁.val) p₀ s z₀ :=
  restart_eq L₀ _ _ (drive_eq cl m t root) s z₀

namespace Diagram
variable {p : J.verts → RoughPin} {w : Coordinates.Range} {z₃ : PhasePoint} {L : RoughSpatialField}
variable (j : Diagram q J x)
def sheets (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (L : RoughSpatialField) :=
  {p : Tape J | p.1 ∈ j.event w B C L p.2}

lemma at_zero (h : p ∈ j.event w B C L z₃) :
    z₃ ∈ Metric.closedBall (0 : PhasePoint) (budget w B C) := by
  have e := (h.1 x).2.1
  rw [RoughRootedForest.vertexPhase_parent] at e
  simpa [roughArrayForest] using e

lemma integrate {μ : J.verts → Measure RoughPin} [∀ y, IsFiniteMeasure (μ y)]
    (bound : ∀ z, Measure.pi μ (j.event w B C L z) ≤ localPrice w B A q J) :
    ((Measure.pi μ).prod volume) (j.sheets w B C L) ≤
      volume39 w B C * localPrice w B A q J := by
  let ball := Metric.closedBall (0 : PhasePoint) (budget w B C)
  have m : MeasurableSet ball := measurableSet_closedBall
  rw [sheets,Measure.prod_apply_symm (j.joint w B C L)]
  calc
    _ ≤ ∫⁻ z, ball.indicator (fun _ => localPrice w B A q J) z ∂volume := by
      refine lintegral_mono fun z => ?_
      change Measure.pi μ (j.event w B C L z) ≤ _
      by_cases h : z ∈ ball
      · rw [indicator_of_mem h]
        exact bound z
      have e : j.event w B C L z = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ u => h (j.at_zero u)
      rw [e,measure_empty]; exact bot_le
    _ = _ := by rw [lintegral_indicator m,setLIntegral_const,mul_comm]; rfl
end Diagram

end
end CoulombR3.Section3.Specification
