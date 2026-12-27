import CoulombR3.Section3.AnchorParent
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {I₀ D₀' : Full n} {e f : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {x : Pair} {mode : Bool} {j₀ j₁ : Core a.q a.J}
variable (num : Numbers r θ η) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)

open Coordinates.Tree

include vc in
lemma same_clock {v v' : TreeVolume.Times a.q}
    (agree : ∀ j : Core a.q a.J, v j.val = v' j.val)
    (x : H.verts) (m : x ∈ a.J.verts) :
    (table a v).anchor x = (table a v').anchor x := by
  induction x using WellFounded.induction (measure (ht a.q.order.forest a.q.order.z)).wf with
  | h x ih =>
    have b := basis_at a v
    have b' := basis_at a v'
    cases y : (table a v).parent x with
    | none =>
      have eq : inner a.J (fun j => (v j,0)) = inner a.J (fun j => (v' j,0)) := by
        funext j
        exact Prod.ext (agree j) rfl
      exact same_anchor (i:=a.i) (S₀:=a.S) (F₀:=a.F) a.lock a.sound a.sub m
        (b.root_iff.mp y) zero_local eq
    | some j =>
      have y' : (table a v').parent x = some j := y
      have d := parent_internal vc m y
      by_cases p : a.q.order.R.Adj x j
      · rw [b.same p,b'.same p]
        exact ih j (b.ord _ _ y) (a.J.edge_vert d)
      rw [Coordinates.Layout.anchor,Coordinates.Layout.anchor,b.other y p,b'.other y' p]
      let e : Ed a.q := ⟨s(j,x),a.sub (b.adj y)⟩
      change max (putTimes a.q v (label a.q e)) 0 =
        max (putTimes a.q v' (label a.q e)) 0
      rw [put_eq,put_eq,agree ⟨e,d⟩]

def epoch (a : Route r H) (p : PinsIn a.q a.J) (x : H.verts) :=
  (table a (observedTimes (extendIn p))).anchor x
lemma epoch_m (a : Route r H) (x : H.verts) : Measurable (fun p => epoch a p x) := by
  apply (anchor_meas (i:=a.i) (q:=a.q) (F₀:=a.F) (S₀:=a.S)
    (u:=fun _ _ => 0) measurable_const x).comp
  apply Measurable.of_eval
  intro j
  unfold observedTimes extendIn
  split
  next h => exact (measurable_pi_apply (⟨j,h⟩ : Core a.q a.J)).fst
  exact measurable_const

include vc in
lemma epoch_eq {p : PinsIn a.q a.J} (d : ∀ j, (p j).1 = time₀ j.val)
    (x : H.verts) (m : x ∈ a.J.verts) :
    epoch a p x = (table a time₀).anchor x := by
  apply same_clock vc _ _ m
  intro j
  change (extendIn p j.val).1 = _
  rw [extendIn,dite_eq_left (show localEdge a.q a.J j.val from j.property)]
  exact d j

end
end CoulombR3.Section3.Anchor
