import CoulombR3.Section3.KickPass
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

variable {L : RoughSpatialField} {F₁ : H.verts → ℝ → R3}
    {Y₁ : ∀ y, RoughLeg (Kick.span B) L.value (F₁ y)}
def tick (v : Times q) (x y : H.verts) := putTimes q v s(x.val,y.val)

structure Played (B : ExtendedBackground) (P : GroupSystem n) (A C : ℝ)
    (x : H.verts) (o : Orientation q) (v : Times q) (z₂ : Phases (Ed q) × PhasePoint)
    (L : RoughSpatialField) (F₁ : H.verts → ℝ → R3)
    (Y₁ : ∀ y, RoughLeg (Kick.span B) L.value (F₁ y)) (r : ℝ) : Prop where
  field : Kick.Field B L
  signal : ∀ y, Signal B P A C y.val (F₁ y)
  root : Kick.path (Y₁ x) r = z₂.2
  edge : ∀ j, Kick.path (Y₁ (o.child j)) (v j)-Kick.path (Y₁ (o.father j)) (v j) = z₂.1 j
variable (run₁ : Played B P A C x o v z₂ L F₁ Y₁ ((scene q i v t₀ F₀ S₀).L.anchor x))

lemma tick_edge {x y : H.verts} (b : q.tree.Adj x y) (v : Times q) :
    tick v x y = v ⟨s(x,y),b⟩ := put_eq v ⟨s(x,y),b⟩

include rel run₁ in
lemma Played.start :
    delta P x (Y₁ x) ((scene q i v t₀ F₀ S₀).L.anchor x) = 0 := by
  have t := run₁.root.trans rel.root
  have x₁ := congrArg Prod.fst t
  have v₁ := congrArg Prod.snd t
  simp only [Kick.path,history] at x₁ v₁
  simp only [delta,x₁,v₁,sub_self,norm_zero,add_zero]

include r₁ lit rel run₁ in
lemma Played.next {y₀ y₁ : H.verts} (a : q.tree.Adj y₀ y₁) :
    delta P y₁ (Y₁ y₁) (pin (tick v y₀ y₁)) ≤
      delta P y₀ (Y₁ y₀) (pin (tick v y₀ y₁)) + 4*slip w B U n := by
  let e : Ed q := ⟨s(y₀,y₁),a⟩
  rw [tick_edge a]
  apply along _ _ run₁.field (run₁.signal _) (run₁.signal _) (r₁.timing e).1
  have l := r₁.crossing lit rel e
  rw [←run₁.edge e,truth] at l
  change ‖(Kick.path (Y₁ y₁) (v e)-Kick.path (Y₁ y₀) (v e)) -
    Restoration.segment P y₁ y₀ (v e)‖ ≤ _
  rcases Sym2.eq_iff.mp (show s(y₀,y₁) = s(o.child e,o.father e) from o.names e) with h|h
  · rw [h.1,h.2,TreeVolume.reverse P,←neg_sub (Kick.path (Y₁ (o.child e)) (v e)),neg_sub_neg,norm_sub_rev]
    exact l
  rw [h.1,h.2]
  exact l

lemma slip_nn (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (n : ℕ) :
    0 ≤ slip w B U n := by
  have u := U.hq
  have v : 0 ≤ U.Cq := zero_le_one.trans u
  have r : 0 ≤ sizeR w B := zero_le_one.trans (boundsR _ _).1
  unfold slip slowRad slowScale; positivity

end
end CoulombR3.Section3.TreeVolume
