import CoulombR3.Section3.VolumeMeasure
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
variable {v : Times q} {o : Orientation q} {r : Rows q x}
    {c : Scene H} {z₀ z₁ : Phases H.verts} {a₀ : State n} {s : ℝ}
    {l : Extra q x → Cell}
variable {use : Set (Ed q)}
def adjust (o : Orientation q) (r : Rows q x) (use : Set (Ed q)) (v : Times q)
    (e : Ed q) (z : PhasePoint) : PhasePoint :=
  if lost q e then z else
    let z' := if r.row e = o.child e then z else -z
    if e.val ∈ q.order.R.edgeSet ∧ e ∈ use then castPin (v e) z' else z'

def decode (o : Orientation q) (r : Rows q x) (use : Set (Ed q)) (v : Times q)
    (z : Phases H.verts) : Phases (Ed q) × PhasePoint :=
  (fun e => adjust o r use v e (z (r.row e)), z x)

lemma adjust_preserves (o : Orientation q) (r : Rows q x) (use : Set (Ed q)) (v : Times q)
    (e : Ed q) : MeasurePreserving (adjust o r use v e) volume volume := by
  have a : MeasurePreserving (fun z : PhasePoint => if r.row e = o.child e then z else -z)
      volume volume := by
    by_cases h : r.row e = o.child e
    · simp only [h,↓reduceIte]; exact (MeasurePreserving.id (volume : Measure PhasePoint))
    simp only [h,↓reduceIte]; exact neg_preserves
  unfold adjust
  by_cases l : lost q e
  · simp only [l,↓reduceIte]; exact (MeasurePreserving.id (volume : Measure PhasePoint))
  by_cases t : e.val ∈ q.order.R.edgeSet ∧ e ∈ use
  · simp only [l,t,↓reduceIte,true_and]; exact (cast_preserves (v e)).comp a
  simp only [l,t,↓reduceIte]; exact a

lemma decode_preserves (o : Orientation q) (r : Rows q x) (use : Set (Ed q)) (v : Times q) :
    MeasurePreserving (decode o r use v) volume (volume.prod volume) := by
  have a : MeasurePreserving (fun z : Phases (Ed q) => fun e => adjust o r use v e (z e)) volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume)
    (adjust_preserves o r use v)
  exact (a.prod (MeasurePreserving.id volume)).comp (read_preserves r)

def Fits (o : Orientation q) (use : Set (Ed q)) (v : Times q) (c : Scene H) :=
  ∀ e ∈ use, e.val ∈ q.order.R.edgeSet → c.L.anchor (o.child e) = pin (v e)

def point (P : GroupSystem n) (y z : H.verts) (t : ℝ) :=
  history P t y - history P t z

def datum (o : Orientation q) (use : Set (Ed q)) (v : Times q) (c : Scene H)
    (P : GroupSystem n) (e : Ed q) :=
  if e.val ∈ q.order.R.edgeSet ∧ e ∉ use then
    point (H:=H) P (o.child e) (o.father e) (c.L.anchor (o.child e))
  else truth o v P e

structure Related (o : Orientation q) (x : H.verts) (use : Set (Ed q)) (v : Times q)
    (c : Scene H) (s : ℝ) (P : GroupSystem n) (y : Phases (Ed q) × PhasePoint) : Prop where
  root : y.2 = history P (c.L.anchor x) x
  kept : ∀ e, e.val ∈ q.order.forest.edgeSet → y.1 e = datum o use v c P e
  free : ∀ e, lost q e → cell s (y.1 e) = cell s (truth o v P e)

end
end CoulombR3.Section3.TreeVolume
