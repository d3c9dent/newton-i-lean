import CoulombR3.Section3.SpeedCharges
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
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

variable {D I₀ : Full n}
    (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pr : Prepared r B A D₀ Z M₀ hn hc)

variable (num : LocalNumbers r θ η) (row : Row r.p ρ h)

def region (a : Route r H) (B : ExtendedBackground) (L : RoughSpatialField) (l : ℕ)
    (M ρ : ℝ) :=
  if clear a ∧ M < 1 then event (Seat.zero a) B L (sizeR r B) (rad r B L l M ρ n)
  else phaseBall (sizeR r B) (Core a.q a.J)

lemma region_meas : MeasurableSet (region a B L l M ρ) := by
  unfold region
  split
  · exact event_meas ..
  exact phase_meas

def gainExp (r : Coordinates.Range) (M ρ : ℝ) := -1+M+ρ+15*r.p.nu

/-- The root and ordinary incoming pins are integrated in their original product law.
The last scale uses only the phase support. -/
theorem velocitygain (stable : FirstEquality.Stable r B U A n)
    (small : Fintype.card a.J.verts ≤ l) (lo : 1/3-ρ ≤ M) (rp : 0 < ρ) :
    (Seat.zero a).pins B U A (region a B L l M ρ) ≤
      baseFee r B A L l * ENNReal.ofReal (Real.log n)^3 * power n (gainExp r M ρ) := by
  have log : 1 ≤ ENNReal.ofReal (Real.log n)^3 := one_le_pow₀ (ENNReal.one_le_ofReal.mpr
    (one_lt_log_of_three_le (by exact_mod_cast stable.large : (3:ℝ) ≤ n)).le)
  have v := r.p.hnu_pos
  unfold region gainExp
  split
  · rename_i z
    exact (cone_rate z.1 stable.law stable.one small).trans
      (mul_le_mul' (mul_le_mul' (le_add_right le_rfl) le_rfl)
        (power_le stable.one (by linarith)))
  rename_i z
  have fe : allowance r B A l ≤ baseFee r B A L l * ENNReal.ofReal (Real.log n)^3 :=
    (le_add_left le_rfl).trans (le_mul_of_one_le_right' log)
  by_cases e : clear a
  · have g : 1 ≤ M := le_of_not_gt (fun h => z ⟨e,h⟩)
    refine (entire_cost stable small (x:=0) ?_).trans
      (mul_le_mul' fe (power_le stable.one (by linarith)))
    exact mul_nonpos_of_nonpos_of_nonneg (slow_nonpos r) (by positivity)
  exact (slow_cost stable small e).trans (mul_le_mul' fe
    (power_le stable.one (by unfold slowLoss;linarith)))

def goal (r : Coordinates.Range) (θ : ℝ) := -1 - 9*θ - expense r
lemma goal_le (pn : 1 ≤ (n:ℝ)) (u : a.cut = none) :
    power n (goal r θ) ≤ a.target θ := by
  apply power_le pn
  rw [Route.targetPower,top_coarse u,goal]
  have h : (insideCost a.q a.J:ℝ) ≤ 2*r.g := by exact_mod_cast inside_le a
  have t := mul_le_mul_of_nonneg_left h (FirstEquality.top_pos r).le
  unfold expense
  linarith

def priceExp (r : Coordinates.Range) (h θ M : ℝ) := debt r - (M-θ+h)
def spend (r : Coordinates.Range) (ρ h θ : ℝ) := -1 -(h-ρ)+debt r+θ+15*r.p.nu

include num row in
lemma enough : spend r ρ h θ < goal r θ := by
  unfold spend goal
  linarith [num.financial,num.pos,row.floor,row.low,r.p.a_pos]

def quote (a : Route r H) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : ℕ) (M ρ h θ : ℝ) : Bill a :=
  ⟨power n (priceExp r h θ M),region a B L l M ρ,region_meas⟩

end
end CoulombR3.Section3.VelocityTest
