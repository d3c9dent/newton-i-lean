import NewtonI.Anchor.Clocks

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : Pair} {fixed mode : Bool}

open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

variable {e f : Physical.Edge A.n}
open scoped Sym2

open NewtonI.Coarse (phaseAt)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m
  area_pos area_scale rangeBox)
open NewtonI.Predict (depth)

def cutDepth (A : Cover.Family) (bg : Physical.Background) (err : ℝ) := (A.n:ℝ)^df bg err
namespace Mount
variable (h : Mount t₁)
def stamp (tm : Timer t₁) (y : Input h.slot) :=
  if h.slot.val.val ∈ t₁.q.order.R.edgeSet then epoch tm (h.bundle y) (t₁.turn.child h.slot.val)
  else y.1.1

lemma stamp_m (tm : Timer t₁) : Measurable (h.stamp tm) := by
  change Measurable (fun y => h.stamp tm y)
  unfold stamp
  split_ifs
  · exact (epoch_m _ _).comp h.bundle_m
  exact measurable_fst.fst

def compare (B : Coarse.Kit) (fixed : Bool) (L : RoughSpatialField)
    (mode : Bool) (y : Input h.slot) := h.travel A B (cutDepth A bg err) fixed L mode y

def origin (tm : Timer t₁) (B : Coarse.Kit) (fixed : Bool) (L : RoughSpatialField)
    (mode : Bool) (y : Input h.slot) :=
  h.compare B fixed L mode y t₁.entry (epoch tm (h.bundle y) t₁.origin)
def relative (tm : Timer t₁) (B : Coarse.Kit) (fixed : Bool) (L : RoughSpatialField)
    (mode : Bool) (y : Input h.slot) :=
  h.compare B fixed L mode y (h.old h.slot) (h.stamp tm y) -
    h.compare B fixed L mode y (h.before (h.old h.slot)) (h.stamp tm y)

def model (tm : Timer t₁) (B : Coarse.Kit) (fixed : Bool) (L : RoughSpatialField)
    (mode : Bool) [Short B] (test : Input h.slot → ℝ≥0∞) (mt : Measurable test) : Test h.slot where
  test := test
  center := h.origin tm B fixed L mode
  edge := h.relative tm B fixed L mode
  mt := mt
  mc := h.travel_m _ _ _ _ _ _ _ ((epoch_m _ _).comp h.bundle_m)
  me := (h.travel_m _ _ _ _ _ _ _ (h.stamp_m tm)).sub (h.travel_m _ _ _ _ _ _ _ (h.stamp_m tm))

structure Witness (B : Coarse.Kit) (fixed : Bool) (L : RoughSpatialField)
    (P : Trial A) (mode : Bool) (p : PinsIn t₁.q t₁.J)
    (y : Input h.slot) : Prop where
  atSlot : y.1.1 = (p h.slot).1
  others : ∀ j : Others h.slot, y.2.2 j = p j.val
  acc : h.Accurate B L fixed mode P (followAt A (cutDepth A bg err) fixed (h.launch mode y) y.2.1) p

variable {p : PinsIn t₁.q t₁.J} {y : Input h.slot}
lemma Witness.times (q₀ : h.Witness B fixed L P mode p y) (j : Core t₁.q t₁.J) :
    (h.bundle y j).1 = (p j).1 := by
  by_cases m : j = h.slot
  · rw [m,Frame.bundle,merge_same];exact q₀.atSlot
  exact congrArg Prod.fst ((merge_other _ _ _ ⟨j,m⟩).trans (q₀.others ⟨j,m⟩))

lemma Witness.close [Short B] (q₀ : h.Witness B fixed L P mode p y) (i : t₁.J.verts) (t : ℝ)
    (ht : t ∈ Icc (-B.Tbar) P.P.s) :
    ‖h.compare B fixed L mode y i t - phaseAt P (code t₁ i) t‖ ≤ price bg A.b P.N mode := by
  unfold compare
  rw [h.recover q₀.others rfl rfl]
  exact q₀.acc.close _ _ ht

lemma Witness.bounded [Short B] (q₀ : h.Witness B fixed L P mode p y) (i : t₁.J.verts) (t : ℝ)
    (ht : t ∈ B.interval) : ‖h.compare B fixed L mode y i t‖ ≤ reach A L fixed := by
  unfold compare
  rw [h.recover q₀.others rfl rfl]
  exact q₀.acc.bounded _ _ ht
end Mount

end
end NewtonI.Anchor

