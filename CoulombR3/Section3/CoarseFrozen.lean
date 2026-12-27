import CoulombR3.Section3.CoarseEight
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

variable {J : H.coe.Subgraph} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

variable {s₁ : ℝ} {fixed : {v // ¬outside J v} → RoughPin} {pins : Subtype (outside J) → RoughPin}
    {z₄ : PhasePoint}

def Stable (J : H.coe.Subgraph) (x : H.verts) (σ : Finset (Ed q)) :=
  ∀ y, (flags σ).Adj x y → y ∈ J.verts

lemma force_inside (tree : q.tree.IsTree) (B : ExtendedBackground)
    (t : Stable J x σ) (p p' : H.verts → RoughPin)
    (agree : ∀ y ∈ J.verts, p y = p' y) :
    (running B tree x σ p).force x = (running B tree x σ p').force x := by
  have a : ¬∃ v, roughChild q.tree tree x (flags σ) v x := by
    rintro ⟨v,u,_⟩; rw [dist_self] at u; omega
  by_cases h : ∃ v, roughChild q.tree tree x (flags σ) x v
  · have m := t _ h.choose_spec.choose_spec.2
    simp only [running,roughIncident,dite_eq_left h,agree _ m]
  simp only [running,roughIncident,dite_eq_right h,ite_eq_right a]

lemma restart_eq {u v : ℝ → R3} (L : RoughSpatialField)
    (hu : IntegrableOn u (Kick.span B)) (hv : IntegrableOn v (Kick.span B))
    (h : u = v) (s : ℝ) (z : PhasePoint) :
    (L.flow (rootTime B s).property hu).atPhase z 0 =
      (L.flow (rootTime B s).property hv).atPhase z 0 := by
  subst v; rfl

lemma fixed_image (B : ExtendedBackground) (L : RoughSpatialField) (j : Board q x)
    (t : Stable J x j.marks) (fixed : {v // ¬outside J v} → RoughPin)
    (pins : Subtype (outside J) → RoughPin) (s : ℝ) (z : PhasePoint) :
    image39 B L j (receive (outside J) fixed pins) s z =
    image39 B L j (receive (outside J) fixed 0) s z := by
  have eq : ∀ v ∈ J.verts, receive (outside J) fixed pins v = receive (outside J) fixed 0 v := by
    intro v h
    let i : {v // ¬outside J v} := ⟨v,not_not.mpr h⟩
    exact ((receive_at _ fixed pins).2 i).trans ((receive_at _ fixed 0).2 i).symm
  exact restart_eq L ((running B j.tree x j.marks _).integrable x)
    ((running B j.tree x j.marks _).integrable x) (force_inside _ B t _ _ eq) s z

def pinArray (o : Orientation q) (p : H.verts → RoughPin) :=
  fun j => p (o.child j)

def freeEdge (tree : q.tree.IsTree) (x : H.verts) (r : x ∈ J.verts)
    (y : Subtype (outside J)) : Ed q :=
  incoming tree x ⟨y.val,fun h => y.property (h.symm ▸ r)⟩

lemma free_inj (tree : q.tree.IsTree) (away : Away o x) (r : x ∈ J.verts) :
    Injective (freeEdge tree x r) := by
  intro v y h
  apply Subtype.ext
  have b := congrArg o.child h
  unfold freeEdge at b
  rwa [(away.endpoints tree _).1,(away.endpoints tree _).1] at b

lemma free_law (tree : q.tree.IsTree) (r : x ∈ J.verts) (ν : Ed q → Measure RoughPin) :
    (fun y : Subtype (outside J) => assign tree x ν y) =
      fun y => ν (freeEdge tree x r y) := by
  funext y
  have a : y.val ≠ x := fun h => y.property (h.symm ▸ r)
  rw [assign,dite_eq_left a]; rfl

lemma fixed_fit (o : Orientation q) (p : H.verts → RoughPin) (z : PhasePoint) :
    IndexFit o (observedTimes (pinArray o p)) (observedData (pinArray o p) z) p := fun _ => rfl

end
end CoulombR3.Section3.TreeVolume
