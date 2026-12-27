import CoulombR3.Section3.SpeedAgainCost
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Specification.Diagram
variable {sub : (twig q J).IsTree} {root i₀ i₁ i₂ : J.verts} {G₁ : SimpleGraph J.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J.verts → RoughPin} {z₀ : PhasePoint}
    {v₀ : Ed q → RoughPin} {σ : Finset (Ed q)} {turn : Orientation q}
    {tree₀ : q.tree.IsTree} {f₁ : PinsIn q J → ℝ} {P₁ : Config (Core q J)}
    {μ : H.verts → Measure RoughPin}

variable {ξ : J.verts} {cut : Option (Sym2 J.verts)} {F₀ : Set (Sym2 (Fin n))}
    {use : Set (Ed q)} {x₀ : H.verts} {m₀ : Mode H}
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)

def emptyRow (tree₀ : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q)) : Board q x :=
  ⟨tree₀,σ,fun _ _ => False,fun _ _ => False⟩

include panel
lemma rehearsal (away : Away turn x₀)
    (ev : Evidence r B U bM ε d Z D₀ A k b m₀ turn x₀ F₀ use v₀ z₀ s)
    (hard₁ : Marked B ev.system A turn σ)
    (hs : t ∈ Icc (-B.Tbar) ev.system.t₁) (y : H.verts) :
    let p := plant tree₀ away v₀
    let z := image39 B data.field (emptyRow tree₀ x₀ σ) p s z₀
    ‖(actual ev.system y t).1 -
      (roughOrbit q.tree tree₀ x₀ data.field (running B tree₀ x₀ σ)
        (Kick.zero B) (fun _ => z) p y t).1‖ ≤ TreeVolume.allowance n := by
  let p := plant tree₀ away v₀
  have hr := ev.earlier.anchor x₀
  have fit : IndexFit turn (observedTimes v₀) (observedData v₀ z₀) p :=
    fun j => plant_at tree₀ away v₀ j
  have pl := ev.earlier.playing panel.lit ev.reading panel.fld tree₀ away hard₁ fit hr
  have a := Played.roughaccurate ev.earlier panel.lit ev.reading pl
    (panel.ok _ ev.earlier.prefixes) panel.fine y t hs
  dsimp only
  rw [congrArg (fun u => image39 B data.field (emptyRow tree₀ x₀ σ) (plant tree₀ away v₀) u z₀)
    ev.moment.symm,image39_eq _ _ _ _ hr]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans a

lemma on_board (away : Away turn x₀)
    (ev : Evidence r B U bM ε d Z D₀ A k b m₀ turn x₀ F₀ use v₀ z₀ s)
    (hard₁ : Marked B ev.system A turn σ) :
    let p := plant tree₀ away v₀
    let row := emptyRow tree₀ x₀ σ
    Matches (flags σ) ∧ row.globalAt r B C data.field (image39 B data.field row p s z₀) p := by
  let row := emptyRow tree₀ x₀ σ
  have h : row.live B A d ev.system turn (observedTimes v₀) :=
    ⟨hard₁,fun _ _ m => False.elim m⟩
  exact ⟨(ev.ready panel row h (fun _ _ m => False.elim m)).1,
    (ev.lies panel away row h (fun j => plant_at tree₀ away v₀ j) (plant_zero ..)).1⟩

end
end CoulombR3.Section3.VelocityTest
