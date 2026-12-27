import CoulombR3.Section3.PlainOuter
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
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

/-- Only discrete data needed for the joint change of variables. -/
structure Ticket (r : Coordinates.Range) (g : ℕ) (H : Full n) where
  q : Branch H
  i : ℕ
  x : H.verts
  F : Set (Sym2 (Fin n))
  S : Set (Sym2 H.verts)
  sound : q.order.Sound r
  nd : q.deleted.Nodup
  eq : q.order.π.omitted = q.deleted.toFinset
  middle : q.order.π.middle = none
  inside : q.order.π.inside = []
  sub : q.order.forest ≤ q.tree
  span : q.tree ≤ H.coe
  tree : q.tree.IsTree
  root : q.order.z x = x
  low : H.coe.IsTree → bridges q = 0
  slot : i ≤ r.g
  dist : F ⊆ H.edgeSet
  main : S ⊆ H.coe.edgeSet
  fixed : rank q F = g
  small : g < r.g

namespace Ticket
variable (a : Ticket r g H)
def turn := (orient a.tree a.x).choose
lemma away : Away a.turn a.x := (orient a.tree a.x).choose_spec
def request : Pins.Request n := ⟨a.i,∅,fun _ => univ,a.q.order.paths⟩
def Compatible (B : ExtendedBackground) (U : Pins.Calibration)
    (A ε D Z b₀ : ℝ) (k : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  Request r B A ε D Z b₀ k a.i hn hc (.plain (H:=H)) ∧
  Result r B A k a.i hn hc .plain a.q ∧
  (∀ j ∈ H.edgeSet, j ∈ Pins.actualF (labels hn hc) r.ν ↔ j ∈ a.F) ∧
  (∀ e ∈ a.q.order.forest.edgeSet, e ∉ a.q.order.R.edgeSet →
    (matched B U (r.q a.i) (edge H hn hc e) ↔ e ∈ a.S))

lemma bridges : TreeVolume.bridges a.q ≤ 2*r.g :=
  (Nat.le_add_right ..).trans (bridges_le a.sound a.sub a.span)
lemma exempt : (exceptional a.F a.q ∅).card ≤ 3*r.g := by
  refine (exceptional_le ..).trans ?_
  have h := a.fixed
  unfold rank at h
  have l := a.bridges
  have s := a.small
  omega
lemma none (z : g = 0) : TreeVolume.bridges a.q = 0 := by
  have e := Nat.add_eq_zero_iff.mp (a.fixed.trans z)
  exact a.low (no_chord a.tree a.span e.1)
end Ticket

theorem choose_plain (cmp : Compiler r B A ε D₀ Z b₀ k n)
    (w : Request r B A ε D₀ Z b₀ k i hn hc (.plain (H:=H))) :
    ∃ q : Branch H, Result r B A k i hn hc .plain q ∧ (H.coe.IsTree → bridges q = 0) := by
  obtain ⟨q,a⟩ := cmp w
  by_cases h : H.coe.IsTree
  · obtain ⟨x⟩ := a.tree.connected.nonempty
    obtain ⟨s,g⟩ := direct_sound a h x
    exact ⟨_,s,fun _ => g⟩
  exact ⟨_,a,fun u => (h u).elim⟩

theorem ticket (cmp : Compiler r B A ε D₀ Z b₀ k n)
    (w : Request r B A ε D₀ Z b₀ k i hn hc (.plain (H:=H)))
    (l : Lane P B U r.p A d bM)
    (eq : Pins.rankH (Pins.actualF (labels hn hc) r.ν) H = g) (small : g < r.g) :
    ∃ a : Ticket r g H, a.Compatible B U A ε D₀ Z b₀ k hn hc := by
  obtain ⟨q,s,low⟩ := choose_plain cmp w
  let F := H.edgeSet ∩ (Pins.actualF (labels hn hc) r.ν : Set _)
  let S := {e ∈ H.coe.edgeSet | matched B U (r.q i) (edge H hn hc e)}
  have f : ∀ j ∈ H.edgeSet, j ∈ Pins.actualF (labels hn hc) r.ν ↔ j ∈ F :=
    fun _ h => ⟨fun u => ⟨h,u⟩,And.right⟩
  obtain ⟨x⟩ := s.tree.connected.nonempty
  have u := s.gen.sound.assign
  refine ⟨⟨q,i,q.order.z x,F,S,s.gen.sound,s.nd,s.eq,s.choice,s.info,s.sub.1,s.sub.2,s.tree,
    (u.2 x _ (u.1 x)).symm,low,w.slot,inter_subset_left,fun _ h => h.1,
    (rank_eq w s l f).symm.trans eq,small⟩,w,s,f,?_⟩
  exact fun _ h _ => ⟨fun m => ⟨edgeSet_mono s.sub.2 (edgeSet_mono s.sub.1 h),m⟩,And.right⟩

end
end CoulombR3.Section3.FirstEquality
