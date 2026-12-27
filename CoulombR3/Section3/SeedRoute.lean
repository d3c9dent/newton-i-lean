import CoulombR3.Section3.SeedVolume
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {tree : q.tree.IsTree} {root : x₀ ∈ J.verts}
    {a : Ed q → RoughPin} {z : PhasePoint} {ρ : Ed q → Measure RoughPin}

variable {G₀ : Config (Core q J) → ℝ≥0∞} {K₀ : ℝ≥0∞}

structure Route (r : Coordinates.Range) (H : Full n) where
  q : Branch H
  i : ℕ
  F : Set (Sym2 (Fin n))
  S : Set (Sym2 H.verts)
  J : H.coe.Subgraph
  ξ : J.verts
  cut : Option (Sym2 J.verts)
  sound : q.order.Sound r
  nd : q.deleted.Nodup
  eq : q.order.π.omitted = q.deleted.toFinset
  middle : q.order.π.middle = cut.map (embedEdge J)
  sub : q.order.forest ≤ q.tree
  span : q.tree ≤ H.coe
  tree : q.tree.IsTree
  stay : q.order.z ξ.val ∈ J.verts
  slot : i ≤ r.g
  dist : F ⊆ H.edgeSet
  main : S ⊆ H.coe.edgeSet
  small : rank q F < r.g
  scant : delta q J F < r.g
  conn : J.Connected
  held : Held tree J
  lock : LocalLock q.order J
  lengths : Lengths q J
  kept : Kept q F
  fixed : graphNullity J.coe = 0 → q.order.z ξ.val = ξ.val

namespace Route
variable (a : Route r H)
def origin := a.q.order.z a.ξ.val
lemma isRoot : a.q.order.z a.origin = a.origin :=
  (a.sound.assign.2 _ _ (a.sound.assign.1 a.ξ.val)).symm
def turn := (orient a.tree a.origin).choose
lemma away : Away a.turn a.origin := (orient a.tree a.origin).choose_spec
def mode := Mode.specified a.J a.ξ a.cut
def Compatible (B : ExtendedBackground) (U : Pins.Calibration)
    (A ε D Z b₀ : ℝ) (k : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  Request r B A ε D Z b₀ k a.i hn hc a.mode ∧
  Result r B A k a.i hn hc a.mode a.q ∧
  (∀ j ∈ H.edgeSet, j ∈ Pins.actualF (labels hn hc) r.ν ↔ j ∈ a.F) ∧
  (∀ e ∈ a.q.order.forest.edgeSet, e ∉ a.q.order.R.edgeSet →
    (matched B U (r.q a.i) (edge H hn hc e) ↔ e ∈ a.S)) ∧ Allowed r B A hn hc a.cut

lemma bridges : TreeVolume.bridges a.q ≤ 2*r.g :=
  (Nat.le_add_right ..).trans (bridges_le a.sound a.sub a.span)
lemma exempt : (exceptional a.F a.q ∅).card ≤ 3*r.g := by
  refine (exceptional_le ..).trans ?_
  have h := a.small
  unfold rank at h
  have l := a.bridges
  omega

lemma rank_one (small : graphNullity a.J.coe ≤ 1) : insideCost a.q a.J = 0 :=
  inside_none a.tree a.held a.conn a.sub a.span a.lengths small

lemma balanced (t : delta a.q a.J a.F = 0) : TreeVolume.bridges a.q = insideCost a.q a.J :=
  bridge_paid a.tree a.held a.conn a.span a.lengths t

end Route

end
end CoulombR3.Section3.Specification
