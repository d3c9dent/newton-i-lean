import NewtonI.Coarse.Paper

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Single
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Coarse

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

/-- A Borel section that preserves phase volume. -/
def Split (f : PhasePoint → PhasePoint) :=
  ∃ l : PhasePoint → PhasePoint, MeasurePreserving l volume volume ∧ RightInverse l f

lemma Split.ident : Split id := ⟨id,MeasurePreserving.id _,fun _ => rfl⟩

lemma Split.comp {f g : PhasePoint → PhasePoint} (h : Split f) (k : Split g) :
    Split (f ∘ g) := by
  obtain ⟨l,a,b⟩ := h
  obtain ⟨r,u,v⟩ := k
  exact ⟨r ∘ l,u.comp a,fun z => (congrArg f (v (l z))).trans (b z)⟩

lemma Split.shift (e : PhasePoint) : Split fun z => z + e := by
  letI : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  exact ⟨_,measurePreserving_add_right volume (-e),fun z => neg_add_cancel_right z e⟩

variable (data : RoughFieldData B.Tbar B.T)

lemma split_flow {s t : ℝ} (hs : s ∈ B.interval) (ht : t ∈ B.interval) {f : ℝ → R3}
    (hi : IntegrableOn f B.interval) :
    Split fun z => (data.field.flow hs hi).atPhase z t := by
  have u : MeasurePreserving (fun z => (data.field.flow ht hi).atPhase z s) volume volume := by
    apply data.field.flow_measurePreserving ht hs hi
    intro r _ z x y
    by_cases h : r ∈ Icc 0 B.T
    · simpa [RoughFieldData.field,RoughFieldData.extend,h] using data.sym r h z x y
    simp [RoughFieldData.field,RoughFieldData.extend,h]
  exact ⟨_,u,fun z => (data.field.flow_restart ht hs ht hi z).trans
    ((data.field.flow ht hi).initial ht z)⟩

lemma split_path (l : List (RoughFrozenPin (-B.Tbar) B.T)) :
    Split (RoughFrozenPin.traverse data.field B.zero l) := by
  induction l with
  | nil => exact Split.ident
  | cons e l ih =>
    exact ih.comp ((split_flow data e.time_mem B.zero e.childForce_int).comp
      ((Split.shift e.offset).comp (split_flow data B.zero e.time_mem e.parentForce_int)))

lemma split_vertex (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q)) (p : H.verts → RoughPin)
    (y : H.verts) {s : ℝ} (hs : s ∈ B.interval) :
    Split fun z => vector (legs B tree x σ data.field z p y) s :=
  (split_flow data B.zero hs ((pulses B tree x σ p).integrable y)).comp
    (split_path data ((roughArrayForest q.tree tree x (pulses B tree x σ p) B.zero ∅ p).rootPath y))

def reroot (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q)) (p : H.verts → RoughPin)
    (y : H.verts) (s : ℝ) :=
  (split_vertex data tree x σ p y (rootTime B s).property).choose

lemma reroot_mp (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q)) (p : H.verts → RoughPin)
    (y : H.verts) (s : ℝ) :
    MeasurePreserving (reroot data tree x σ p y s) volume volume :=
  (split_vertex data tree x σ p y (rootTime B s).property).choose_spec.1

lemma reroot_correct (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q)) (p : H.verts → RoughPin)
    (y : H.verts) {s : ℝ} (hs : s ∈ B.interval) (z : PhasePoint) :
    vector (legs B tree x σ data.field (reroot data tree x σ p y s z) p y) s = z := by
  have h := (split_vertex data tree x σ p y (rootTime B s).property).choose_spec.2 z
  change vector (legs B tree x σ data.field (reroot data tree x σ p y s z) p y)
    (rootTime B s) = z at h
  rw [show rootTime B s = ⟨s,hs⟩ from projIcc_of_mem _ hs] at h
  exact h

end
end NewtonI.Single
