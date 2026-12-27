import CoulombR3.Section3.CoarseLook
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

variable {use : Set (Ed q)} {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}


variable {τ : State n → ℝ}

variable (r₁ : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)

open Kick
variable {z₂ : Phases (Ed q) × PhasePoint} {j₀ i₀ : Fin n}
variable (lit : Light w B U M ε d Z D A C k b n)
    (rel : Related o x use v (scene q i v t₀ F₀ S₀) (TreeVolume.radius w H m) P z₂)

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable (fld : Kick.Field B L) (h : Marked B P A o σ) (fix₁ : IndexFit o v z₂ p)
    (fine₁ : Fine w B U Z D k b n) (acc : Accurate w B A P) (cp : 1 ≤ C)
    (base : p x = 0)

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

structure Board (q : Branch H) (x : H.verts) where
  tree : q.tree.IsTree
  marks : Finset (Ed q)
  ask : H.verts → H.verts → Prop
  short : H.verts → H.verts → Prop

namespace Board
variable (j : Board q x)

def globalAt (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (L : RoughSpatialField) (z : PhasePoint) (p : H.verts → RoughPin) :=
  roughGlobal q.tree j.tree x L (running B j.tree x j.marks) (Kick.zero B) (fun _ => z)
    (good w B C j.tree x j.marks) (budget w B C) p

def contact (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (L : RoughSpatialField) (z : PhasePoint) (p : H.verts → RoughPin) (a b : H.verts) :=
  roughClose q.tree j.tree x L (running B j.tree x j.marks) (Kick.zero B) (fun _ => z)
    (budget w B C * brush n) a b p ∧
    (j.short a b → p ∈ roughCycleTest q.tree j.tree x (flags j.marks) L
      (running B j.tree x j.marks) (Kick.zero B) (fun _ => z) (good w B C j.tree x j.marks)
      (fun _ => Kick.speed n) (budget w B C) (budget w B C * brush n) a b)

def event (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (L : RoughSpatialField) (z : PhasePoint) :=
  {p : H.verts → RoughPin | j.globalAt w B C L z p ∧
    ∀ a b, j.ask a b → j.contact w B C L z p a b}

def live (B : ExtendedBackground) (A d : ℝ) (P : GroupSystem n)
    (o : Orientation q) (v : Times q) :=
  Marked B P A o j.marks ∧ ∀ a b, j.ask a b →
    a ≠ b ∧ Seen B A P a b ∧ (j.short a b → TestedPath B P A d o j.tree v a b)

def sound (j : Board q x) :=
  Matches (flags j.marks) ∧ ∀ a b, j.ask a b → j.short a b →
    roughOneHard q.tree j.tree x (flags j.marks) s(a,b)
end Board

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

include r₁ lit in
theorem Realizes.certify (cap₁ : Low w B Z D A n) (g : J₁.live B A d P o v)
    (u : ∀ a b, J₁.short a b → chordCycleLen q.tree s(a,b) ≤ 300) :
    J₁.sound :=
  ⟨r₁.pattern lit g.1, fun a b h t =>
    r₁.one g.1 cap₁ J₁.tree ((g.2 _ _ h).2.2 t) x (u a b t)⟩

include lit rel r₁ acc fine₁ cp base fix₁ fld in
theorem Realizes.event (away : Away o x) (g : J₁.live B A d P o v)
    (actual : Reaches w B A n) (d₁ : d ≤ 1/100) :
    p ∈ J₁.event w B C L (reset B J₁.tree x J₁.marks L p (r₁.anchor x) z₂.2) := by
  have c := r₁.global_test lit rel fld g.1 fix₁ fine₁ acc cp base J₁.tree (away:=away) (r₁.anchor x)
  have run := r₁.playing lit rel fld J₁.tree away g.1 fix₁ (r₁.anchor x)
  refine ⟨c,fun a b l => ?_⟩
  obtain ⟨ne,u,h⟩ := g.2 _ _ l
  obtain ⟨t,k,bnd⟩ := Played.meet r₁ lit rel fine₁ acc cp run actual ne u
  have kt : t ∈ Icc 0 B.T := ⟨k.1,k.2.trans r₁.ends⟩
  refine ⟨⟨t,kt,bnd⟩,fun m =>
    ⟨fun y _ => (c y).1,fun _ _ y _ => (c y).1,fun y _ => (c y).2.2,
      r₁.tiny_pins lit rel fix₁ fine₁ cp J₁.tree away d₁ (h m),t,kt,bnd,fun y z on₁ => ?_⟩⟩
  exact Played.apart r₁ lit rel g.1 fix₁ fine₁ acc cp run away J₁.tree _ _ on₁.1 k

end
end CoulombR3.Section3.TreeVolume
