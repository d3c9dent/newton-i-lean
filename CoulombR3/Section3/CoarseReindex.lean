import CoulombR3.Section3.CoarseTicket
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} {cp : 1 ≤ C}

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}

def assign (tree : q.tree.IsTree) (x : H.verts) (ν : Ed q → Measure RoughPin)
    (y : H.verts) := if h : y ≠ x then ν (incoming tree x ⟨y,h⟩) else Measure.dirac 0

def receive (free : H.verts → Prop) [DecidablePred free]
    (fixed : {y // ¬free y} → RoughPin) (a : Subtype free → RoughPin) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : H.verts => RoughPin) free).symm (a,fixed)

lemma receive_m (free : H.verts → Prop) [DecidablePred free]
    (fixed : {y // ¬free y} → RoughPin) :
    Measurable (receive free fixed) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : H.verts => RoughPin) free).symm.measurable.comp
    (measurable_id.prodMk measurable_const)

lemma receive_at (free : H.verts → Prop) [DecidablePred free]
    (fixed : {y // ¬free y} → RoughPin) (a : Subtype free → RoughPin) :
    (∀ y : Subtype free, receive free fixed a y = a y) ∧
    (∀ y : {y // ¬free y}, receive free fixed a y = fixed y) := by
  have h := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : H.verts => RoughPin) free).apply_symm_apply
    (a,fixed)
  exact ⟨congrFun (congrArg Prod.fst h),congrFun (congrArg Prod.snd h)⟩

def plant (tree : q.tree.IsTree) (away : Away o x) (a : Ed q → RoughPin) :=
  receive (fun y => y ≠ x) (fun _ => 0) (MeasurableEquiv.piCongrLeft
    (fun _ : Down x => RoughPin) (index tree away) a)

lemma plant_zero (tree : q.tree.IsTree) (away : Away o x) (a : Ed q → RoughPin) :
    plant tree away a x = 0 :=
  (receive_at (fun y => y ≠ x) (fun _ => 0) _).2 ⟨x,not_not.mpr rfl⟩

lemma plant_at (tree : q.tree.IsTree) (away : Away o x) (a : Ed q → RoughPin) (j : Ed q) :
    plant tree away a (o.child j) = a j := by
  let e := index tree away
  let f := MeasurableEquiv.piCongrLeft (fun _ : Down x => RoughPin) e
  exact ((receive_at (fun y => y ≠ x) (fun _ => 0) (f a)).1 (e j)).trans
    (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Down x => RoughPin) e a j)

lemma assign_ok (tree : q.tree.IsTree) (x : H.verts) (law : UniformFees w B U A n)
    (m : Mode H) (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) :
    BranchLaw w B A x (assign tree x (net w B U A q m F₀ use)) := by
  refine ⟨by simp [assign],fun y e => ?_⟩
  rw [assign,dite_eq_left e]
  exact law q m F₀ use _

lemma plant_mp (tree : q.tree.IsTree) (away : Away o x)
    (ν : Ed q → Measure RoughPin) [∀ j, IsFiniteMeasure (ν j)] :
    MeasurePreserving (plant tree away) (Measure.pi ν) (Measure.pi (assign tree x ν)) := by
  let D := fun y : H.verts => y ≠ x
  let u := fun _ : {y // ¬ D y} => (0 : RoughPin)
  let μ := assign tree x ν
  let e := index tree away
  let f := MeasurableEquiv.piCongrLeft (fun _ : Down x => RoughPin) e
  have v (y : Down x) : μ y = ν (e.symm y) := by simp [μ,assign,y.property,e,index]
  let ins (y : H.verts) : IsFiniteMeasure (μ y) := by
    unfold μ assign; split <;> infer_instance
  have t : (fun j => μ (e j)) = ν := by
    ext1 j
    rw [v,e.symm_apply_apply]
  have mp := measurePreserving_piCongrLeft (fun y : Down x => μ y) e
  rw [t] at mp
  have f₁ : MeasurePreserving f (Measure.pi ν) (Measure.pi (fun y : Down x => μ y)) := mp
  have g : MeasurePreserving (receive D u) (Measure.pi (fun y : Down x => μ y)) (Measure.pi μ) := by
    refine ⟨receive_m D u,Measure.ext fun E mE => ?_⟩
    rw [Measure.map_apply (receive_m D u) mE]
    have k := roughPi_apply_fixed μ D u mE
    have eq : (fun y => if h : D y then μ y else Measure.dirac (u ⟨y,h⟩)) = μ := by
      funext y
      unfold μ assign u D; split <;> rfl
    rw [eq] at k
    exact k.symm
  exact g.comp f₁

end
end CoulombR3.Section3.TreeVolume
