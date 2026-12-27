import CoulombR3.Section3.SeedShade
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 240000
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

variable {f₁ : PinsIn q J → ℝ} {P₁ : Config (Core q J)}

def Route.entry (a : Route r H) : a.J.verts := ⟨a.origin,a.stay⟩
lemma Route.twigs (a : Route r H) : (twig a.q a.J).IsTree := internal_tree a.tree a.held a.ξ

lemma embed_m : Measurable (extendIn (q:=q) (J:=J)) := by
  apply Measurable.of_eval
  intro j
  by_cases h : localEdge q J j
  · simp only [extendIn,dite_eq_left h]
    exact measurable_pi_apply _
  simp only [extendIn,dite_eq_right h]
  exact measurable_const

attribute [local irreducible] scene extendIn
namespace Seat
variable (p₁ : Seat a)
def clock (y : PinsIn a.q a.J) :=
  anchorAt a.q a.origin a.i p₁.u a.F a.S (extendIn y)
lemma clock_meas : Measurable p₁.clock := by
  have m : Measurable (observedTimes (q:=a.q)) :=
    Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  unfold clock anchorAt
  simpa only [Function.comp_def] using (anchor_meas (i:=a.i) (F₀:=a.F) (S₀:=a.S) p₁.meas a.origin).comp (m.comp embed_m)
lemma clock_eq (v : Ed a.q → RoughPin) :
    p₁.clock (inner a.J v) = anchorAt a.q a.origin a.i p₁.u a.F a.S v := by
  refine same_anchor a.lock a.sound a.sub a.stay a.isRoot p₁.loc ?_
  funext j
  simp only [inner,extendIn,dite_eq_left j.property]
def region (B : ExtendedBackground) (C : ℝ) (L₀ : RoughSpatialField) :=
  shadow (root:=a.entry) a.held a.away a.twigs r B C L₀ p₁.clock

lemma region_meas : MeasurableSet (p₁.region B C L₀) :=
  shadow_m _ _ p₁.clock_meas

lemma region_mem (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    {e₀ : Ed a.q → RoughPin}
    (ev : Evidence r B U bM ε d Z D₀ A k b a.mode a.turn a.origin a.F p₁.use e₀ z₀
      (anchorAt a.q a.origin a.i p₁.u a.F a.S e₀))
    {u v : a.J.verts}
    (t : One B A d ev.system a.turn (observedTimes e₀) a.tree u.val v.val) :
    (inner a.J e₀,z₀) ∈ p₁.region B C data.field :=
  lies_in_shadow (root:=a.entry) (i₀:=u) (i₁:=v) (sub:=a.twigs) a.held a.away panel ev t (p₁.clock_eq _)
end Seat

end
end CoulombR3.Section3.Specification
