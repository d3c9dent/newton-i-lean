import CoulombR3.Section3.SpreadPayout
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ} {cost : ℝ≥0∞}

variable (bounds : Layout.Scaled n (sizeR r B) (freight r B A n) F Y₁ u₁ J₂)
    (gate : Layout.Gates B L C (Layout.coverSize (sizeR r B) J₂) (sizeR r B))

def invoice (a : Route r H) (B : ExtendedBackground) (L : RoughSpatialField)
    (A C R F Y₁ u₁ : ℝ) (price : ℝ≥0∞) : Specification.Test a where
  seat := Seat.zero a
  majorant y := price * value (Seat.zero a) B L A C R F Y₁ u₁ y
  measurable := measurable_const.mul value_m

variable (run : Specification.Ready r B U bM ε d Z D₀ A b₀ η θ k b n K)
include vc s₀ bd bounds gate run
theorem collect {v : Pins.Request n} {price : ℝ≥0∞} (legal : a.Legal B U A k b hn hc v)
    (cap : ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤ price)
    (ok : ∀ t ∈ a.useTimes B U A d bM Z k b hn hc v,
       ∀ z, (Seat.zero a).RelationAt P (project a.q t) z →
         Billable (Seat.zero a) B L A R F Y₁ u₁ J₂ hn hc t z) :
    (invoice a B L A C R F Y₁ u₁ price).Captures B U bM d Z A k b hn hc 1 := by
  refine ⟨v,legal,Seat.unchanged ?_ ?_ ?_⟩
  · exact Pins.eligible_meas (run.tables.tab _ vc.1.phys) _ _ legal.2.2
  · exact fun t m => Seat.original vc (legal.sub m) (Nat.le_succ b)
  intro t _ z rel
  rw [weight_id s₀.pay vc.1] at cap
  unfold rawCost
  refine mul_le_mul' ((mul_le_of_le_one_right' (min_le_right ..)).trans cap) ?_
  refine payout vc s₀ bd bounds gate (b:=b+1) (bM:=bM) (d:=d) (p₁:=Seat.zero a)
    (R:=R) (z₂:=z) ?_
  intro t' e eq
  exact ⟨Seat.original vc (legal.sub e) (Nat.le_succ b),ok t' e z (eq.symm ▸ rel)⟩

end
end CoulombR3.Section3.Spread
