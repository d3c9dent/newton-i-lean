import CoulombR3.Section3.SpeedRadius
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

def fixed (r : Coordinates.Range) (B : ExtendedBackground) (A W : ℝ) (l : ℕ) :=
  area W * (ENNReal.ofReal (TreeVolume.constant r B A) * ENNReal.ofReal (B.T - -B.Tbar) *
    ENNReal.ofReal (ceiling r B A)^l)

lemma fixed_fin (r : Coordinates.Range) (B : ExtendedBackground) (A W : ℝ) (l : ℕ) :
    fixed r B A W l ≠ ⊤ := by unfold fixed; have := area_fin W; finiteness

lemma factor_eq (p : 1 ≤ (n:ℝ)) :
    factor r B A W l n = fixed r B A W l * ENNReal.ofReal (Real.log n)^3 := by
  have cp : 0 ≤ TreeVolume.constant r B A := zero_le_one.trans (le_max_left ..)
  rw [factor,fixed,TreeVolume.fee,ENNReal.ofReal_mul cp,ENNReal.ofReal_pow (Real.log_nonneg p)]
  ring

def fixedCone (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (L : RoughSpatialField) (l : ℕ) :=
  (l*l:ℕ) * (fixed r B A (sizeR r B) l * ballFee B L (sizeVelocity r B L l))

lemma cone_fin (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (L : RoughSpatialField) (l : ℕ) : fixedCone r B A L l ≠ ⊤ := by
  have := fixed_fin r B A (sizeR r B) l
  unfold fixedCone ballFee; finiteness

lemma ball_eq (pn : 0 < (n:ℝ)) :
    ballFee B L (rad r B L l M ρ n) = ballFee B L (sizeVelocity r B L l) *
      power n (-1+M+ρ) := by
  unfold ballFee rad FirstEquality.power
  rw [show -1+M+ρ=radExp M ρ * (↑(2:ℕ):ℝ) by unfold radExp;push_cast;ring,
     Real.rpow_mul_natCast pn.le,← ENNReal.ofReal_mul' (sq_nonneg _)]
  congr 1
  ring

def allowance (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (l : ℕ) :=
  unitFee r B A ^ l * area (sizeR r B)

lemma allowance_fin (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (l : ℕ) :
    allowance r B A l ≠ ⊤ := by
  have := area_fin (sizeR r B)
  unfold allowance unitFee;finiteness

def baseFee (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (L : RoughSpatialField) (l : ℕ) := fixedCone r B A L l + allowance r B A l

lemma base_fin (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (L : RoughSpatialField) (l : ℕ) : baseFee r B A L l ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨cone_fin r B A L l,allowance_fin r B A l⟩

theorem cone_rate (c : clear a) (law : UniformFees r B U A n) (pn : 1 ≤ (n:ℝ))
    (small : Fintype.card a.J.verts ≤ l) :
    p₁.pins B U A (event p₁ B L (sizeR r B) (rad r B L l M ρ n)) ≤
      fixedCone r B A L l * ENNReal.ofReal (Real.log n)^3 * power n (-1+M+ρ) := by
  have p := zero_lt_one.trans_le pn
  refine (clear_cost c law p small (rad_pos _ _ _ _ _ _ p)).trans ?_
  rw [factor_eq pn,ball_eq p,fixedCone]
  exact le_of_eq (by ring)

end
end CoulombR3.Section3.VelocityTest
