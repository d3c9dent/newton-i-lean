import NewtonI.Anchor.Reuse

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
open TreeVolume.Kick (cast_sub)
variable {h : Mount t₁}
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (sc : Stable bg P)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m
  area_pos area_scale rangeBox)
open NewtonI.Predict (depth)

namespace Frame
variable (h : Frame D I)
lemma plant_congr {p' : I → RoughPin} (eq : ∀ j, j ≠ h.slot → p j = p' j)
    (B : Coarse.Kit) (L : RoughSpatialField) (X : ℝ → Pair) (y : V) :
    h.plant B L X p y = h.plant B L X p' y := by
  induction y using WellFounded.induction (measure (D.dist h.left)).wf with
  | h y ih =>
    conv_lhs => rw [plant]
    conv_rhs => rw [plant]
    by_cases u : h.free y
    · have v := (h.free_iff (h.idx y)).mp (by rw [h.out_idx u.1];exact u)
      have b : D.dist h.left (h.pred y) < D.dist h.left y := (h.below y u.1).le
      simp only [dite_eq_left u,eq _ v,ih _ b]
    simp only [dite_eq_right u]

def launch (mode : Bool) (y : Input h.slot) := if mode then 0 else pin y.1.1
def bundle (y : Input h.slot) := merge h.slot y.1 y.2.2
def travel (A : Cover.Family) (B : Coarse.Kit) (D₀ : ℝ) (fixed : Bool)
    (L : RoughSpatialField) (mode : Bool) (y : Input h.slot) :=
  h.walk B L (followAt A D₀ fixed (h.launch mode y) y.2.1) (h.bundle y)

lemma bundle_m : Measurable h.bundle :=
  merge_m measurable_fst measurable_snd.snd
lemma launch_m (mode : Bool) : Measurable (h.launch mode) := by
  change Measurable (fun y => h.launch mode y)
  unfold launch pin
  split_ifs;exact measurable_const;exact measurable_fst.fst.max measurable_const

lemma travel_m (A : Cover.Family) (B : Coarse.Kit) (D₀ : ℝ) (fixed : Bool)
    (L : RoughSpatialField) (mode : Bool) [Short B] (i : V)
    {u : Input h.slot → ℝ} (m : Measurable u) :
    Measurable (fun y => h.travel A B D₀ fixed L mode y i (u y)) :=
  h.walk_m B L (moves A.D.B A.n (radius A.n D₀ fixed) (h.launch_m _) measurable_snd.fst) h.bundle_m _ m

lemma recover [Short B] {y : Input h.slot} (eq : ∀ j : Others h.slot, y.2.2 j = p j.val)
    (init : y.2.1 = x) (s₁ : h.launch mode y = s) (i : V) (t : ℝ) :
    h.travel A B D₀ fixed L mode y i t =
      h.walk B L (followAt A D₀ fixed s x) p i t := by
  have a : ∀ j, j ≠ h.slot → h.bundle y j = p j := by
    intro j m
    exact (merge_other _ _ _ ⟨j,m⟩).trans (eq ⟨j,m⟩)
  rw [travel,init,s₁,walk,walk,h.plant_congr a]
end Frame

end
end NewtonI.Anchor
