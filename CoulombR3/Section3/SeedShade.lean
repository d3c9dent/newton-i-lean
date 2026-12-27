import CoulombR3.Section3.SeedImages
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

variable {f₁ : PinsIn q J → ℝ} {P₁ : Config (Core q J)}

variable (panel : Panel r B U bM ε d Z D₀ A C k b n data)
include held away panel
lemma lies_in_shadow {e₀ : Ed q → RoughPin}
    (ev : Evidence r B U bM ε d Z D₀ A k b (.specified J ξ cut) o root.val F₀ use e₀ z₀ s)
    (t : One B A d ev.system o (observedTimes e₀) tree i₀.val i₁.val)
    (at₀ : f₁ (inner J e₀) = s) :
    (inner J e₀,z₀) ∈ shadow held away sub r B C data.field f₁ := by
  obtain ⟨σ,hσ⟩ := ev.mark
  let row := source tree root.val σ i₀.val i₁.val
  have h : row.live B A d ev.system o (observedTimes e₀) := by
    refine ⟨hσ,?_⟩
    intro i j m
    obtain ⟨rfl,rfl⟩ := m
    exact ⟨t.1.ne,t.2.2.1,t.2.2.2⟩
  have g := ev.ready panel row h (by
    intro i j l
    change q.tree.dist i j < 8 at l
    change q.tree.dist i j + 1 ≤ 300
    omega)
  have c := closed_of_evidence panel ev hσ
  have r₁ := up_sound (sub:=sub) (root:=root) (σ:=σ)
    (fun a => t.1.ne (congrArg Subtype.val a)) t.2.1 g
  have z := ev.lies panel away row h (fun j => plant_at tree away e₀ j) (plant_zero ..)
  refine ⟨⟨(shrink J σ,i₀,i₁),r₁⟩,?_⟩
  change _ ∈ (direct sub root (shrink J σ) i₀ i₁).event _ _ _ _
    (redirect _ _ (direct sub root (shrink J σ) i₀ i₁) (replant held away (inner J e₀)) (f₁ (inner J e₀)) z₀)
  rw [at₀,redirect_now (tree:=tree) c g.1 (replant_at held away e₀)]
  exact up_event c g.1 (replant_at held away e₀) z

end
end CoulombR3.Section3.Specification
