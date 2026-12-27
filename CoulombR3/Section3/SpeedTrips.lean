import CoulombR3.Section3.SpeedReturn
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
variable (held : Held tree₀ J) (away : Away turn root.val)
abbrev Trips (sub : (twig q J).IsTree) (root : J.verts) :=
  {i : SimpleGraph J.verts × J.verts × J.verts // ordinary sub root i.1 i.2.1 i.2.2}

def sketch (i : Trips sub root) : Diagram q J root :=
  direct sub root i.val.1 i.val.2.1 i.val.2.2

def returns (held : Held tree₀ J) (away : Away turn root.val) (sub : (twig q J).IsTree)
    (r : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (L : RoughSpatialField) (f₁ : PinsIn q J → ℝ) : Set (Config (Core q J)) :=
  {p | ∃ i : Trips sub root, let y := replant held away p.1
    (y, redirect B L (sketch i) y (f₁ p.1) p.2) ∈ again r B C L (sketch i) i.val.2.1 i.val.2.2}

attribute [local irreducible] drive replant
include held away
lemma returns_m (mf : Measurable f₁) : MeasurableSet (returns held away sub r B C L f₁) := by
  have mh : Measurable (replant held away) :=
    (replant_mp held away (fun _ => Measure.dirac 0)).measurable
  simp only [returns,ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  let j := sketch i
  have u : Measurable (fun p : Config (Core q J) =>
      redirect B L j (replant held away p.1) (f₁ p.1) p.2) := by
    have q₁ := j.input_m B root
    let h := fun p : Config (Core q J) => replant held away p.1
    have m : Measurable h := mh.comp measurable_fst
    have mc : Measurable fun p : Config (Core q J) × ℝ =>
        (drive B j.tree root j.marks (h p.1)).force root p.2 := by
      let t := fun p : Config (Core q J) × ℝ => (h p.1,p.2)
      have mt : Measurable t := (m.comp measurable_fst).prodMk measurable_snd
      simpa only [Function.comp_def,t] using q₁.comp mt
    refine L.pulse_flow_measurable (g:=fun p : Config (Core q J) =>
        (drive B j.tree root j.marks (h p)).force root)
      mc
      (fun p => (drive B j.tree root j.marks (h p)).integrable root)
      ?_ measurable_const (fun p => (rootTime B (f₁ p.1)).property) (fun _ => Kick.zero B) measurable_snd
    exact (continuous_subtypeVal.comp continuous_projIcc).measurable.comp (mf.comp measurable_fst)
  exact (again_m (r:=r) (B:=B) (C:=C) (L:=L) (i₀:=i.val.2.1) (i₁:=i.val.2.2) j).preimage ((mh.comp measurable_fst).prodMk u)

lemma returns_cost (mf : Measurable f₁) (data : RoughFieldData B.Tbar B.T)
    (cp : 1 ≤ C) (pn : 0 < (n:ℝ)) (st : step n ≤ lag n)
    (small : Fintype.card J.verts ≤ l)
    (ν : Ed q → Measure RoughPin) [∀ j, IsFiniteMeasure (ν j)]
    (law : BranchLaw r B A root.val (assign tree₀ root.val ν)) :
    ((internalFee J ν).prod volume) (returns held away sub r B C data.field f₁) ≤
      (Fintype.card (Trips sub root):ℝ≥0∞)*(factor r B A (budget r B C) l n * hitFee (budget r B C) n) := by
  let fin := law.finite
  refine fuse_sheets (replant_mp held away ν)
    (fun i : Trips sub root => again r B C data.field (sketch i) i.val.2.1 i.val.2.2)
    (fun i => again_m (sketch i)) _ (returns_m held away mf)
    (fun i a => redirect B data.field (sketch i) (replant held away a) (f₁ a))
    (fun _ _ => redirect_mp ..) (fun _ _ h => h) ?_
  intro i
  exact again_budget (sketch i) i.property data cp pn st small law

omit held away in
theorem trip_count {l : ℕ} (small : Fintype.card J.verts ≤ l) :
    Fintype.card (Trips sub root) ≤ menuBound l := by
  have h : Fintype.card (SimpleGraph J.verts) ≤ Fintype.card (J.verts → J.verts → Prop) :=
    Fintype.card_le_of_injective (fun g : SimpleGraph J.verts => g.Adj) (by
      intro g f e;change g.Adj = f.Adj at e;ext i j;rw [e])
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_prop,← pow_mul] at h
  refine (Fintype.card_le_of_injective (fun u : Trips sub root => u.val)
    Subtype.val_injective).trans ?_
  rw [Fintype.card_prod,Fintype.card_prod]
  have z := Nat.mul_le_mul small small
  exact Nat.mul_le_mul (h.trans (Nat.pow_le_pow_right (by decide) z)) z


end
end CoulombR3.Section3.VelocityTest
