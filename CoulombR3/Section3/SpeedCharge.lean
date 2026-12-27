import CoulombR3.Section3.SpeedEpoch
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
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
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

def clear (a : Route r H) := ∀ j : Core a.q a.J, ¬ tagged a.F a.q j.val

lemma taxless (c : clear a) (law : UniformFees r B U A n) (pn : 0 < (n:ℝ)) :
    p₁.pins B U A = p₁.reduced B U A := by
  have t : taxCount a.F a.q p₁.use (Subtype.val : Core a.q a.J → Ed a.q) = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun j m => c j
      (Finset.mem_filter.mp m).2.2.1)
  rw [p₁.payment law pn,t]
  simp

lemma taxed (c : ¬clear a) :
    0 < taxCount a.F a.q (Seat.zero a).use (Subtype.val : Core a.q a.J → Ed a.q) := by
  unfold clear at c
  push Not at c
  obtain ⟨j,m⟩ := c
  obtain ⟨v,eq,u⟩ := a.kept _ m
  have e := label_injective a.q eq
  rw [e] at u
  exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,m,Set.notMem_empty _⟩⟩

theorem clear_cost (c : clear a) (law : UniformFees r B U A n) (pn : 0 < (n:ℝ))
    (small : Fintype.card a.J.verts ≤ l) (hr : 0 < R) :
    p₁.pins B U A (event p₁ B L W R) ≤
      (l*l:ℕ) * (factor r B A W l n * ballFee B L R) := by
  have f := assign_ok a.tree a.origin law a.mode a.F p₁.use
  let _ := fun j : a.J.verts => f.finite j.val
  rw [taxless c law pn,event,(frame_mp p₁ B A law).measure_preimage (close_meas (age_timed p₁)).nullMeasurableSet]
  exact close_cost (age_timed p₁) small (fun y => f.mass y.val)
    (fun y h => f.pins y.val (fun v => h (Subtype.ext v))) hr

theorem entire_cost (h : FirstEquality.Stable r B U A n) (small : Fintype.card a.J.verts ≤ l)
    {x : ℝ} (cost : slowLoss r * taxCount a.F a.q p₁.use
      (Subtype.val : Core a.q a.J → Ed a.q) ≤ x) :
    p₁.pins B U A (phaseBall W _) ≤ unitFee r B A ^ l * area W * power n x := by
  let := laws_fin h.law (zero_lt_one.trans_le h.one) a.q a.mode a.F p₁.use
  have c : Fintype.card (Core a.q a.J) ≤ l :=
    (Fintype.card_le_of_injective (fun j => (place a j).val)
      (Subtype.val_injective.comp (place a).injective)).trans small
  have g := h.group a.mode a.F p₁.use (Subtype.val : Core a.q a.J → Ed a.q)
  have z := g.trans (mul_le_mul' (pow_le_pow_right₀ (unit_le ..) c)
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h.one cost)))
  have e : phaseBall W (Core a.q a.J) = univ ×ˢ Metric.closedBall (0 : PhasePoint) W := by
    ext i; simp [phaseBall]
  rw [Seat.pins,e,Measure.prod_prod,mul_right_comm]
  exact mul_le_mul' z le_rfl

lemma slow_nonpos (r : Coordinates.Range) : slowLoss r ≤ 0 := by
  unfold slowLoss
  linarith [r.p.hnu_lt,r.hz,r.hu']

theorem slow_cost (h : FirstEquality.Stable r B U A n) (small : Fintype.card a.J.verts ≤ l)
    (c : ¬clear a) :
    (Seat.zero a).pins B U A (phaseBall W _) ≤ unitFee r B A ^ l * area W * power n (slowLoss r) := by
  refine entire_cost h small ?_
  have one : 1 ≤ (taxCount a.F a.q (Seat.zero a).use
      (Subtype.val : Core a.q a.J → Ed a.q) : ℝ) := by
    exact_mod_cast (show 1 ≤ _ from taxed c)
  simpa only [mul_one] using mul_le_mul_of_nonpos_left one (slow_nonpos r)

end
end CoulombR3.Section3.VelocityTest
