import CoulombR3.Section3.SpreadNumbers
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

include num pn
lemma cap_m (B : ExtendedBackground) (M : ℝ) :
    traceCap r B M n ≤ (1+2*bulkK0 r.β+scaleMax r B)*tolerance n M θ := by
  have p := zero_lt_one.trans_le pn
  have q : 0 ≤ scaleMax r B := by
    unfold scaleMax
    linarith [(boundsR B.toVlasovBackground r.β).1,B.hL0,show sizeR r B = spanR B.toVlasovBackground r.β from rfl]
  have k : (0:ℝ) ≤ 1+2*bulkK0 r.β := by positivity
  unfold tolerance
  rcases min_choice (1:ℝ) ((n:ℝ)^(-(1/2:ℝ)+(θ+M/2))) with e|e
  · rw [e,mul_one]
    exact (min_le_right ..).trans (le_add_of_nonneg_left k)
  rw [e]
  refine (min_le_left ..).trans (mul_le_mul (le_add_of_nonneg_right q)
    (Real.rpow_le_rpow_of_exponent_le pn ?_) (by exact (Real.rpow_pos_of_pos p _).le) (add_nonneg k q))
  linarith [num.gam]

include branch ul al
lemma reserve (f : F ≤ (n:ℝ)^θ) (_fn : 0 ≤ F) :
    shift a * (F*(n:ℝ)^coarse r H a.mode*(n:ℝ)^(2*a₁)) ≤ 2*tolerance n M θ := by
  have p := zero_lt_one.trans_le pn
  unfold VelocityTest.shift
  split
  · simp only [zero_mul]
    unfold tolerance; positivity
  next h =>
    have b := branch.resolve_left h
    rw [TreeVolume.radius,boxScaleP0_eq_rpow p,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans ?_ (risk_large pn b num.pos.le)
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f (by positivity))
        (by positivity)) (by positivity)) ?_
    rw [←Real.rpow_add p,←Real.rpow_add p,←Real.rpow_add p]
    exact Real.rpow_le_rpow_of_exponent_le pn (by linarith [num.room a ul])

lemma shift_m : shift a ≤ 2*tolerance n M θ := by
  have p := zero_lt_one.trans_le pn
  have m := reserve (a:=a) num pn branch ul al (Real.one_le_rpow pn num.pos.le) zero_le_one
  exact (le_mul_of_one_le_right (shift_nn a p)
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le le_rfl (Real.one_le_rpow pn
        ((FirstEquality.top_pos r).le.trans (coarse_bounds ..).1)))
      (Real.one_le_rpow pn (by linarith : 0 ≤ 2*a₁)))).trans m

lemma finance {m : ℝ} (f : F ≤ (n:ℝ)^θ) (fn : 0 ≤ F)
    (mx : m ≤ (n:ℝ)^coarse r H a.mode) (wn : 0 ≤ W)
    (gap : ((n:ℝ)^(2*a₁))⁻¹ ≤ F*W*m) : shift a ≤ 2*tolerance n M θ*W := by
  have p := zero_lt_one.trans_le pn
  have ge : 1 ≤ F*W*m*(n:ℝ)^(2*a₁) := by
    rw [←one_div] at gap
    exact (div_le_iff₀ (by positivity)).mp gap
  have e := ge.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mx
    (mul_nonneg fn wn)) (by positivity))
  calc
    _ ≤ shift a * (F*W*(n:ℝ)^coarse r H a.mode*(n:ℝ)^(2*a₁)) :=
      le_mul_of_one_le_right (shift_nn a p) e
    _ = shift a * (F*(n:ℝ)^coarse r H a.mode*(n:ℝ)^(2*a₁))*W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (reserve num pn branch ul al f fn) wn

end
end CoulombR3.Section3.Spread
