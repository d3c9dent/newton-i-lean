import CoulombR3.Section3.CoarseIncident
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

def legs (B : ExtendedBackground) (tree : q.tree.IsTree) (x : H.verts)
    (σ : Finset (Ed q)) (L : RoughSpatialField) (z₃ : PhasePoint)
    (p : H.verts → RoughPin) (y : H.verts) :=
  RoughLeg.ofSpatialFlow L (Kick.zero B) ((running B tree x σ p).integrable y)
    ((roughArrayForest q.tree tree x (running B tree x σ p) (Kick.zero B) ∅ p).vertexPhase
      L (Kick.zero B) (fun _ => z₃) y)

def reset (B : ExtendedBackground) (tree : q.tree.IsTree) (x : H.verts)
    (σ : Finset (Ed q)) (L : RoughSpatialField) (p : H.verts → RoughPin)
    {s : ℝ} (hs : s ∈ Kick.span B) (z₂ : PhasePoint) :=
  (L.flow hs ((running B tree x σ p).integrable x)).atPhase z₂ 0

lemma legs_zero (B : ExtendedBackground) (tree : q.tree.IsTree) (x : H.verts)
    (σ : Finset (Ed q)) (L : RoughSpatialField) (z₃ : PhasePoint)
    (p : H.verts → RoughPin) (y : H.verts) :
    Kick.path (legs B tree x σ L z₃ p y) 0 =
      (roughArrayForest q.tree tree x (running B tree x σ p) (Kick.zero B) ∅ p).vertexPhase
        L (Kick.zero B) (fun _ => z₃) y :=
  (L.flow (Kick.zero B) ((running B tree x σ p).integrable y)).initial (Kick.zero B) _

lemma root_at_zero (B : ExtendedBackground) (tree : q.tree.IsTree) (x : H.verts)
    (σ : Finset (Ed q)) (L : RoughSpatialField) (z₃ : PhasePoint) (p : H.verts → RoughPin) :
    Kick.path (legs B tree x σ L z₃ p x) 0 = z₃ := by
  rw [legs_zero,RoughRootedForest.vertexPhase_parent]
  simp [roughArrayForest]

include lit rel r₁ in
theorem Realizes.playing (fld : Kick.Field B L) (tree : q.tree.IsTree) (away : Away o x)
    (h : Marked B P A o σ) (l : IndexFit o v z₂ p) (hs : s ∈ Kick.span B) :
    Played B P A C x o v z₂ L (running B tree x σ p).force
      (legs B tree x σ L (reset B tree x σ L p hs z₂.2) p) s := by
  let g := running B tree x σ p
  let α := fun _ : H.verts => reset B tree x σ L p hs z₂.2
  let F := roughArrayForest q.tree tree x g (Kick.zero B) ∅ p
  refine ⟨fld,r₁.signals lit rel tree away h l,?_,fun j => ?_⟩
  · change (L.flow (Kick.zero B) (g.integrable x)).atPhase
      (F.vertexPhase L (Kick.zero B) α x) s = z₂.2
    have a := root_at_zero B tree x σ L (α x) p
    rw [legs_zero] at a
    change F.vertexPhase L (Kick.zero B) α x = (L.flow hs (g.integrable x)).atPhase z₂.2 0 at a
    rw [a,L.flow_restart hs (Kick.zero B) hs,(L.flow hs _).initial hs]
  have time := (r₁.timing j).1
  have d := down_pos tree (away.ne j)
  have a := roughArrayForest_child_at_raw q.tree tree x g L (Kick.zero B) p α d
    time time _ _ (l j)
  dsimp only at a
  rw [away.parent tree,(L.flow time _).initial time] at a
  change F.vertexAt L (Kick.zero B) (g.integrable (o.child j)) α (o.child j) (v j) -
    F.vertexAt L (Kick.zero B) (g.integrable (o.father j)) α (o.father j) (v j) = z₂.1 j
  rw [show F.vertexAt L (Kick.zero B) (g.integrable (o.child j)) α (o.child j) (v j) = _
    from a,add_sub_cancel_left]

end
end CoulombR3.Section3.TreeVolume
