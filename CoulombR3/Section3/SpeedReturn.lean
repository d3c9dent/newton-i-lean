import CoulombR3.Section3.SpeedFrozen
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

lemma again_phase (j : Diagram q J root) : again r B C L j i₀ i₁ ⊆ phaseBall (budget r B C) J.verts := by
  rintro ⟨p,z⟩ h
  have e := (h.1 root).2.1
  rw [RoughRootedForest.vertexPhase_parent] at e
  change z ∈ Metric.closedBall (0 : PhasePoint) (budget r B C)
  simpa [roughArrayForest] using e

lemma again_budget (j : Diagram q J root) (e : ordinary j.tree root j.marks i₀ i₁)
    (data : RoughFieldData B.Tbar B.T) (cp : 1 ≤ C) (pn : 0 < (n:ℝ)) (st : step n ≤ lag n)
    (small : Fintype.card J.verts ≤ l) (law : BranchLaw r B A root.val μ) :
    ((Measure.pi (fun y : J.verts => μ y.val)).prod volume) (again r B C data.field j i₀ i₁) ≤
      factor r B A (budget r B C) l n * hitFee (budget r B C) n := by
  let ν := fun y : J.verts => μ y.val
  have m := again_m (r:=r) (B:=B) (C:=C) (L:=data.field) (i₀:=i₀) (i₁:=i₁) j
  letI : ∀ y, IsFiniteMeasure (ν y) := fun y => law.finite _
  unfold factor
  rw [mul_assoc (area _),mul_right_comm _ _ (hitFee _ _)]
  apply phase_cost m (again_phase j)
  intro z
  have neq : i₀.val ≠ root.val := by
    intro h
    have eq : i₀ = root := Subtype.ext h
    obtain ⟨lt,_,_⟩ := e
    simp [eq] at lt
  have k := many (show 1 ≤ ceiling r B A from le_max_left ..) small
    (ν:=ν) (fun y => law.mass _) (Finset.univ.erase i₀)
  exact (roughPi_update_fiber ν i₀ _ ((measurable_id.prodMk measurable_const) m)
    (fun p => once_more j e data cp pn st (law.pins _ neq) p z)).trans (mul_le_mul' le_rfl k)

end
end CoulombR3.Section3.VelocityTest
