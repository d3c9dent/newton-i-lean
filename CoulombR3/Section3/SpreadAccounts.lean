import CoulombR3.Section3.SpreadMild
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

open Mild
lemma mild_tally (r : Coordinates.Range) (B : ExtendedBackground) (L : RoughSpatialField)
    (C R A F : ℝ) (l : ℕ) (ap : 0 < A) : Mild (charges r B L C R A F l) := by
  let W := sizeR r B
  have u : 0 < markFee B.T B.Tbar W A :=
    markFee_pos B.hT B.hTbar (zero_lt_one.trans_le (size_one r B)) ap
  have e : Mild (fun n => ENNReal.ofReal (freight r B A n)) :=
    (real 1).plus ((real _).times Mild.log (Eventually.of_forall fun _ => u.le))
  have f : ∀ᶠ n in atTop, 0 ≤ 3 * freight r B A n := by
    filter_upwards [eventually_ge_atTop 3] with n h
    have m := log_pos_of_three_le (by exact_mod_cast h : 3 ≤ (n:ℝ))
    change 0 ≤ 3 * (1+markFee B.T B.Tbar W A * Real.log n)
    positivity
  have d : Mild (fun n => ENNReal.ofReal (2*postage (freight r B A n) W (2*F))) :=
    (real 2).times ((((real 3).times e (Eventually.of_forall fun _ => by norm_num)).times
      (real (2*F)) f).plus (real _)) (Eventually.of_forall fun _ => by norm_num)
  have s : Mild (fun n => Layout.penalty n (freight r B A n) l) :=
    (e.pow l).mul ((bins.pow 2).pow l)
  have p := (d.mul s).mul (Mild.const (Loop.allowance_fin B L C R l))
  exact (Mild.const (show (l:ℝ≥0∞)^2 ≠ ⊤ by finiteness)).mul ((bins.pow 3).mul p)

def allFees (r : Coordinates.Range) (B : ExtendedBackground) (L : RoughSpatialField)
    (A F : ℝ) (l n : ℕ) :=
  charges r B L (testSize r B L l) (reach r B l) A F l n + VelocityTest.allowance r B A l

lemma allFees_small (r : Coordinates.Range) (B : ExtendedBackground) (L : RoughSpatialField)
    (F : ℝ) (l : ℕ) (ap : 0 < A) : Mild (allFees r B L A F l) :=
  (mild_tally r B L _ _ A F l ap).add (Mild.const (VelocityTest.allowance_fin r B A l))

def amplify (n : ℕ) (a₁ M θ : ℝ) := power n (-1+M+2*a₁+2*θ)

lemma scale_le (pn : 1 ≤ (n:ℝ)) : ENNReal.ofReal ((n:ℝ)^(2*a₁)*tolerance n M θ^2) ≤
    amplify n a₁ M θ := by
  have p := zero_lt_one.trans_le pn
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (risk_small pn M) (by positivity)).trans_eq ?_)
  rw [←Real.rpow_add p]
  congr 1
  ring

end
end CoulombR3.Section3.Spread
