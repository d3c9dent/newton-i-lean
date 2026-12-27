import NewtonI.Single.Change

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

variable {h : Ed q} {ω : Ed q → Measure RoughPin}
    {E : Set (H.verts → RoughPin)} {K : ℝ≥0∞} {data : RoughFieldData B.Tbar B.T}

/-- Only the root and one prescribed pin are held fixed. -/
def loose (x y z : H.verts) := z ≠ x ∧ z ≠ y

lemma fixed_pair (tree : q.tree.IsTree) (e : q.tree.Adj x y) :
    cutOK tree x (loose x y) := by
  intro v m b p
  by_cases l : v = x
  · subst v
    exact fun c => open_root tree x x (by simp [except]) b p c.1
  have t : v = y := by_contra fun f => m ⟨l,f⟩
  subst v
  have k := (eq_treePath_of_isPath q.tree tree e.isPath_toWalk).symm
  rw [k] at p
  simp [Adj.toWalk] at p
  exact fun u => p.elim u.1 u.2

lemma frozen_mass [∀ i, IsFiniteMeasure (μ i)] (ne : y ≠ x)
    (r : μ x univ = 1) :
    Measure.pi (fun i : {v // ¬loose x y v} => μ i) univ = μ y univ := by
  let w : {v // ¬loose x y v} := ⟨y,by simp [loose]⟩
  rw [Measure.pi_univ,Finset.prod_eq_single w]
  · intro i _ u
    have e : i.val = x := by_contra fun g => i.property ⟨g,fun b => u (Subtype.ext b)⟩
    rw [e];exact r
  simp

lemma at_child (tree : q.tree.IsTree) (away : Away o x)
    (ν : Ed q → Measure RoughPin) (i : Ed q) :
    assign tree x ν (o.child i) = ν i := by
  rw [assign,dite_eq_left (away.ne i)]
  exact congrArg ν ((index tree away).symm_apply_apply i)

lemma free_laws (tree : q.tree.IsTree) (away : Away o x)
    (agree : ∀ i, i ≠ h → ν i = ω i) :
    (fun v : Subtype (loose x (o.child h)) => assign tree x ν v) =
    (fun v : Subtype (loose x (o.child h)) => assign tree x ω v) := by
  funext v
  rw [assign,assign,dite_eq_left v.property.1,dite_eq_left v.property.1]
  apply agree
  intro e
  exact v.property.2 ((away.endpoints tree ⟨_,v.property.1⟩).1.symm.trans (congrArg o.child e))

lemma sections [∀ i, IsFiniteMeasure (ν i)] (tree : q.tree.IsTree) (away : Away o x)
    (agree : ∀ i, i ≠ h → ν i = ω i)
    (me : MeasurableSet E)
    (each : ∀ fixed, Measure.pi (fun v : Subtype (loose x (o.child h)) => assign tree x ω v)
      (roughPinSection (loose x (o.child h)) fixed E) ≤ K) :
    Measure.pi (assign tree x ν) E ≤ K * ν h univ := by
  haveI : ∀ i, IsFiniteMeasure (assign tree x ν i) := fun i => by
    unfold assign; split <;> infer_instance
  rw [roughPi_apply_sections _ (loose x (o.child h)) me,free_laws tree away agree]
  refine (lintegral_mono (g:=fun _ => K) each).trans_eq ?_
  rw [lintegral_const,frozen_mass (away.ne h) (by simp [assign]),at_child tree away]

end
end NewtonI.Coarse.Single

