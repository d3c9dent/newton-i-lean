import CoulombR3.Section3.SeedSheets
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 320000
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

abbrev Rows (sub : (twig q J).IsTree) (root : J.verts) :=
  {i : SimpleGraph J.verts × J.verts × J.verts // qualified sub root i.1 i.2.1 i.2.2}

def form (i : Rows sub root) : Diagram q J root :=
  direct sub root i.val.1 i.val.2.1 i.val.2.2

def shadow (held : Held tree J) (away : Away o root.val) (sub : (twig q J).IsTree)
    (r : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (L : RoughSpatialField) (f₁ : PinsIn q J → ℝ) : Set (Config (Core q J)) :=
  {p | ∃ i : Rows sub root, let y := replant held away p.1
    y ∈ (form i).event r B C L (redirect B L (form i) y (f₁ p.1) p.2)}

attribute [local irreducible] drive replant
include held away
lemma shadow_m (mf : Measurable f₁) : MeasurableSet (shadow held away sub r B C L₀ f₁) := by
  have mh : Measurable (replant held away) :=
    (replant_mp held away (fun _ => Measure.dirac 0)).measurable
  simp only [shadow,ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  let j := form i
  have u : Measurable (fun p : Config (Core q J) =>
      redirect B L₀ j (replant held away p.1) (f₁ p.1) p.2) := by
    have q₁ := j.input_m B root
    let h := fun p : Config (Core q J) => replant held away p.1
    have m : Measurable h := mh.comp measurable_fst
    have mc : Measurable fun p : Config (Core q J) × ℝ =>
        (drive B j.tree root j.marks (h p.1)).force root p.2 := by
      let t := fun p : Config (Core q J) × ℝ => (h p.1,p.2)
      have mt : Measurable t := (m.comp measurable_fst).prodMk measurable_snd
      simpa only [Function.comp_def,t] using q₁.comp mt
    refine L₀.pulse_flow_measurable (g:=fun p : Config (Core q J) =>
        (drive B j.tree root j.marks (h p)).force root)
      mc
      (fun p => (drive B j.tree root j.marks (h p)).integrable root)
      ?_ measurable_const (fun p => (rootTime B (f₁ p.1)).property) (fun _ => Kick.zero B) measurable_snd
    exact (continuous_subtypeVal.comp continuous_projIcc).measurable.comp (mf.comp measurable_fst)
  exact (j.joint r B C L₀).preimage ((mh.comp measurable_fst).prodMk u)

lemma shadow_cost (mf : Measurable f₁) (data : RoughFieldData B.Tbar B.T)
    (solo : Solo r B A C data.field n) (ν : Ed q → Measure RoughPin) [∀ j, IsFiniteMeasure (ν j)]
    (law : BranchLaw r B A root.val (assign tree root.val ν)) :
    ((internalFee J ν).prod volume) (shadow held away sub r B C data.field f₁) ≤
      (Fintype.card (Rows sub root):ℝ≥0∞)*(volume39 r B C*localPrice r B A q J) := by
  let fin := law.finite
  refine fuse_sheets (replant_mp held away ν)
    (fun i : Rows sub root => (form i).sheets r B C data.field)
    (fun i => (form i).joint r B C data.field) _ (shadow_m held away mf)
    (fun i a => redirect B data.field (form i) (replant held away a) (f₁ a))
    (fun _ _ => redirect_mp ..) (fun _ _ h => h) ?_
  intro i
  exact (form i).integrate (solo tree sub root _ _ _ i.property _ law)

end
end CoulombR3.Section3.Specification
