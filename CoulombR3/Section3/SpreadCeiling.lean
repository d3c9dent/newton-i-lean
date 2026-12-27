import CoulombR3.Section3.SpreadAccounts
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

def fullBill (a : Route r H) (B : ExtendedBackground) (θ M b₁ : ℝ) : Bill a :=
  ⟨power n (θ-M-b₁),phaseBall (sizeR r B) _,measurable_snd Metric.isClosed_closedBall.measurableSet⟩

def order (a : Route r H) (B : ExtendedBackground) (L : RoughSpatialField)
    (A θ F a₁ b₁ M : ℝ) (l : ℕ) :=
  if M < 1 then invoice a B L A (testSize r B L l) (reach r B l) F ((n:ℝ)^(2*a₁))
    (tolerance n M θ) (power n (θ-M-b₁))
  else (fullBill a B θ M b₁).test (Seat.zero a)

include pn saving en in
lemma overhead : power n (θ-M-b₁) * (allFees r B data.field A F l n *
    amplify n a₁ M θ) ≤ a.target θ := by
  have p := zero_lt_one.trans_le pn
  refine (mul_le_mul' le_rfl (mul_le_mul' en le_rfl)).trans ?_
  rw [amplify,←power_plus p,←power_plus p]
  exact power_le pn (by unfold Route.targetPower;linarith)

include run small al num saving en in
lemma full_cost (lm : 1 ≤ M) :
    ((fullBill a B θ M b₁).test (Seat.zero a)).Costs B U A θ := by
  have p := run.ready.setup.prices.one
  have e : (Seat.zero a).pins B U A (phaseBall (sizeR r B) _) ≤ VelocityTest.allowance r B A l := by
    have h := entire_cost (p₁:=Seat.zero a) (W:=sizeR r B) run.ready.setup.prices.toStable small
      (x:=0) (mul_nonpos_of_nonpos_of_nonneg (slow_nonpos _) (by positivity))
    simpa only [VelocityTest.allowance,power_zero,mul_one] using h
  refine Bill.cheap _ ((mul_le_mul' le_rfl (e.trans ?_)).trans (overhead (M:=M) p en saving))
  refine le_mul_of_le_of_one_le (le_add_self) ?_
  simpa only [amplify,power_zero] using power_le p (show 0 ≤ -1+M+2*a₁+2*θ by linarith [num.pos])

include vc run cap in
lemma full_capture :
    ((fullBill a B θ M b₁).test (Seat.zero a)).Captures B U bM d Z A k b hn hc 1 := by
  refine Bill.capture vc run.ready _ cap ?_
  intro t w z rel
  change z.2 ∈ Metric.closedBall (0 : PhasePoint) (sizeR r B)
  rw [Metric.mem_closedBall,dist_zero_right]
  exact root_bounded w vc rel run.panel

end
end CoulombR3.Section3.Spread
