import CoulombR3.Section3.SpreadCeiling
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

variable {a₁ b₁ x₁ F : ℝ}

variable (num : Numbers r θ η) (pn : 1 ≤ (n:ℝ)) (hm : 0 ≤ M)
    (branch : insideCost a.q a.J = 0 ∨ mu₁ ≤ M)
    (ul : a₁ ≤ r.α) (al : 0 ≤ a₁)

variable (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
  (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
  (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
  (bd : TreeVolume.Bounded r B A n) {I₀ : Full n}
  (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
  (ok : Scale r B A P) (me : η ≤ M)
  (up : SmallEdges B A M hn hc (a.J.map H.hom) ∨ 1 ≤ M)
  (small : Fintype.card a.J.verts ≤ l) (c : clear a)
  (fp : 1 ≤ F) (fl : F ≤ (n:ℝ)^θ)
  (en : allFees r B data.field A F l n ≤ power n θ)
  (saving : 2*a₁+13*θ+12*coarse r H a.mode * insideCost a.q a.J ≤ b₁)
  (cap : ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤
    power n (θ-M-b₁))

include run num hm ul al sample small c fp fl en saving in
theorem order_cost :
    (order a B data.field A θ F a₁ b₁ M l).Costs B U A θ := by
  unfold order
  split
  · have p := sample.one
    have h : 0 ≤ reach r B l := by unfold reach;linarith [budget_low r B l,size_one r B]
    refine afford sample (scale_ready num hm ul al sample l fp fl) (gate ..) h small c ?_
    refine (mul_le_mul' le_rfl (mul_le_mul' ?_ (scale_le p))).trans (overhead (M:=M) p en saving)
    exact le_self_add
  exact full_cost num al run small en saving (by linarith)

include run num hm ul al sample small c fp fl vc bd g ok me up branch cap in
theorem order_capture {v : Pins.Request n}
    (legal : a.Legal B U A k b hn hc v)
    (loc : ∀ t ∈ a.useTimes B U A d bM Z k b hn hc v, Found a B A a₁ F hn hc t) :
    (order a B data.field A θ F a₁ b₁ M l).Captures B U bM d Z A k b hn hc 1 := by
  unfold order
  split
  · rename_i h
    refine collect vc sample bd (scale_ready num hm ul al sample l fp fl) (gate ..) run.ready legal cap ?_
    intro t m z rel
    have live := Seat.original vc (legal.sub m) (Nat.le_succ b)
    exact estimate num hm branch ul al vc live rel c run.panel bd g ok me (up.resolve_right h.not_ge)
      small fp fl h (loc t m)
  exact full_capture vc run cap

end
end CoulombR3.Section3.Spread
