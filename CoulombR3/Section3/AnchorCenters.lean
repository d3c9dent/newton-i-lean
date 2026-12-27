import CoulombR3.Section3.AnchorTravel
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

namespace Mount
variable (h : Mount a) (att : h.Attached e)
    (u : Only B A hn hc (a.J.map H.hom) e)

variable {y : Input h.slot} {test : Input h.slot → ℝ≥0∞} {mt : Measurable test}

def stamp (y : Input h.slot) :=
  if h.slot.val.val ∈ a.q.order.R.edgeSet then epoch a (h.bundle y) (a.turn.child h.slot.val)
  else y.1.1

lemma stamp_m : Measurable h.stamp := by
  change Measurable (fun y => h.stamp y)
  unfold stamp
  split_ifs
  · exact (epoch_m _ _).comp h.bundle_m
  exact measurable_fst.fst

def compare (B : ExtendedBackground) (U : Pins.Calibration) (L : RoughSpatialField)
    (mode : Bool) (y : Input h.slot) := h.travel r B U L n mode y

def origin (B : ExtendedBackground) (U : Pins.Calibration) (L : RoughSpatialField)
    (mode : Bool) (y : Input h.slot) :=
  h.compare B U L mode y a.entry (epoch a (h.bundle y) a.origin)
def relative (B : ExtendedBackground) (U : Pins.Calibration) (L : RoughSpatialField)
    (mode : Bool) (y : Input h.slot) :=
  h.compare B U L mode y (h.old h.slot) (h.stamp y) -
    h.compare B U L mode y (h.before (h.old h.slot)) (h.stamp y)

def model (B : ExtendedBackground) (U : Pins.Calibration) (L : RoughSpatialField)
    (mode : Bool) (test : Input h.slot → ℝ≥0∞) (mt : Measurable test) : Model h.slot where
  test := test
  center := h.origin B U L mode
  edge := h.relative B U L mode
  mt := mt
  mc := h.travel_m _ _ _ _ _ _ _ ((epoch_m _ _).comp h.bundle_m)
  me := (h.travel_m _ _ _ _ _ _ _ h.stamp_m).sub (h.travel_m _ _ _ _ _ _ _ h.stamp_m)

structure Witness (B : ExtendedBackground) (U : Pins.Calibration) (L : RoughSpatialField)
    (bM : ℝ) (l : ℕ) (P : GroupSystem n) (mode : Bool) (p : PinsIn a.q a.J)
    (y : Input h.slot) : Prop where
  atSlot : y.1.1 = (p h.slot).1
  others : ∀ j : Others h.slot, y.2.2 j = p j.val
  acc : h.ResultAt P B U bM l L mode p (h.launch mode y) y.2.1

variable {p : PinsIn a.q a.J}
lemma Witness.times (q₀ : h.Witness B U L bM l P mode p y) (j : Core a.q a.J) :
    (h.bundle y j).1 = (p j).1 := by
  by_cases m : j = h.slot
  · rw [m,Frame.bundle,merge_same];exact q₀.atSlot
  exact congrArg Prod.fst ((merge_other _ _ _ ⟨j,m⟩).trans (q₀.others ⟨j,m⟩))

lemma Witness.close (q₀ : h.Witness B U L bM l P mode p y) (i : a.J.verts) (t : ℝ)
    (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    ‖h.compare B U L mode y i t - actual P (code a i) t‖ ≤ Frame.budget r B U bM l mode n := by
  unfold compare
  rw [h.recover q₀.others rfl rfl]
  exact q₀.acc.close _ _ ht

lemma Witness.bounded (q₀ : h.Witness B U L bM l P mode p y) (i : a.J.verts) (t : ℝ)
    (ht : t ∈ Kick.span B) : ‖h.compare B U L mode y i t‖ ≤ Frame.reach B r U := by
  unfold compare
  rw [h.recover q₀.others rfl rfl]
  exact q₀.acc.bounded _ _ ht
end Mount

end
end CoulombR3.Section3.Anchor
