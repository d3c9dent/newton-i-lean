import CoulombR3.Section3.CoarsePanel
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

variable (panel : Panel w B U M ε d Z D A C k b n data)
  {anchor : (Ed q → RoughPin) → ℝ} {a : Ed q → RoughPin} {z₂ : Phases (Ed q) × PhasePoint}
  {E₁ : Set (Config (Ed q))}

def observedTimes (a : Ed q → RoughPin) : Times q := fun j => (a j).1
def observedData (a : Ed q → RoughPin) (z : PhasePoint) :
    Phases (Ed q) × PhasePoint := (fun j => (a j).2,z)

/-- A true history giving the specified measurement, with all internal auxiliary
choices retained. The anchor is a single time for the fixed pins. -/
structure Evidence (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A : ℝ) (k b : ℕ) (m : Mode H) (o : Orientation q) (x : H.verts)
    (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) (a : Ed q → RoughPin)
    (z : PhasePoint) (s : ℝ) where
  system : GroupSystem n
  slot : ℕ
  base : ℝ
  clocks : H.verts → ℝ
  marks : Set (Sym2 H.verts)
  earlier : Realizes w B U M ε d Z D A base k b slot q m (observedTimes a) clocks F₀ marks system
  reading : Related o x use (observedTimes a) (scene q slot (observedTimes a) clocks F₀ marks)
    (TreeVolume.radius w H m) system (observedData a z)
  moment : (scene q slot (observedTimes a) clocks F₀ marks).L.anchor x = s

variable {z₄ : PhasePoint} {s : ℝ}
    (e : Evidence w B U M ε d Z D A k b m o x F₀ use a z₄ s)

include e in
lemma Evidence.mark : ∃ σ, Marked B e.system A o σ := getFlags .. 

include e panel in
lemma Evidence.ready (J : Board q x) (t : J.live B A d e.system o (observedTimes a))
    (u : ∀ a b, J.short a b → chordCycleLen q.tree s(a,b) ≤ 300) :
    J.sound :=
  e.earlier.certify panel.lit panel.low t u

include e panel in
lemma Evidence.lies (away : Away o x) (J : Board q x)
    (t : J.live B A d e.system o (observedTimes a))
    (fit : IndexFit o (observedTimes a) (observedData a z₄) p) (r : p x = 0) :
    p ∈ J.event w B C data.field (image39 B data.field J p s z₄) := by
  have l := e.earlier
  have m₁ := l.anchor x
  have h := l.event panel.lit e.reading panel.fld fit panel.fine
    (panel.ok _ l.prefixes) panel.nn r away t panel.hit panel.small
  have b : s ∈ Kick.span B := e.moment ▸ m₁
  rw [image39_eq B data.field J p b]
  have time : (⟨_,m₁⟩ : Kick.span B) = ⟨s,b⟩ := Subtype.ext e.moment
  change p ∈ J.event w B C data.field (pos39 B data.field J p ⟨s,b⟩ z₄)
  rw [← time]
  exact h

end
end CoulombR3.Section3.TreeVolume
