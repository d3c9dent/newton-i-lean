-- Adapted from CoulombR3/Section3/LedgerPrice.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerJoin
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E : Finset (Sym2 V)}
    {s t a b c p q r d C R K Q : ℝ} {J : Set ℝ} {n k : ℕ}
    {X Y Z : ℝ → PhasePoint} {H : V → ℝ → PhasePoint}
    {P P' : V → PhasePoint} {z₀ : PhasePoint} {α β γ : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω]

variable {M : Model V} {L₁ : Scene B V}

namespace Model

/-- Uniform price of eliminating one vertex. It is independent of all
the radii, velocity scales, the number of vertices, and the fixed paths. -/
def price (B : Coarse.Kit) (C : ℝ) :=
  max 1 (max (kernelFactor (2*C))
    (max (unitBallVolumeR3 ^ 2 * C ^ 6) (C_WB2 C) * (B.T - -B.Tbar)))

def bill (M : Model V) (B : Coarse.Kit) :=
  ENNReal.ofReal (price B M.C)

lemma price_one (B : Coarse.Kit) (C : ℝ) : 1 ≤ price B C := le_max_left ..
lemma bill_one (M : Model V) (B : Coarse.Kit) : 1 ≤ M.bill B :=
  ENNReal.one_le_ofReal.mpr (price_one ..)

lemma two_le (M : Model V) (B : Coarse.Kit) : M.two ≤ M.bill B :=
  ENNReal.ofReal_le_ofReal ((le_max_left ..).trans (le_max_right ..))

lemma fee_covers (M : Model V) : 1 ≤ M.fee * ENNReal.ofReal M.b := by
  have h := M.cut.pos
  have p := M.up
  rw [fee,← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ h.ne']
  exact ENNReal.one_le_ofReal.mpr p

lemma direct_covers (M : Model V) (e : Sym2 V) :
    M.direct e * ENNReal.ofReal (M.rate e) ≤ ENNReal.ofReal M.loss * M.fee := by
  have h := M.cut.pos
  have u := M.up
  have p := M.dp
  have v := M.rate_pos e
  rw [direct,fee,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = M.loss * (1 / M.b) := by field_simp
    _ ≤ _ := by gcongr

lemma mass_price (M : Model V) (B : Coarse.Kit) (e : Sym2 V) :
    ENNReal.ofReal (unitBallVolumeR3 ^ 2 * M.C ^ 6 * M.q e ^ 2) *
      volume (B.interval) ≤ M.bill B := by
  rw [Coarse.Kit.interval, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  have h := M.qp e
  have a : unitBallVolumeR3 ^ 2 * M.C ^ 6 * M.q e ^ 2 ≤
      unitBallVolumeR3 ^ 2 * M.C ^ 6 :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ h.le (M.qt e))
  have t : 0 ≤ B.T - -B.Tbar := by linarith [B.early.trans_le B.span, B.early]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (a.trans (le_max_left ..)) t).trans ((le_max_right ..).trans (le_max_right ..)))

lemma square_price (M : Model V) (B : Coarse.Kit) :
    ENNReal.ofReal M.b ^ 2 * (ENNReal.ofReal (C_WB2 M.C / M.b ^ 2) *
      volume (B.interval)) ≤ M.bill B := by
  have h := M.cut.pos
  have t : 0 ≤ B.T - -B.Tbar := by linarith [B.early.trans_le B.span, B.early]
  rw [← mul_assoc, ← ENNReal.ofReal_pow h.le, ← ENNReal.ofReal_mul (sq_nonneg _),
    mul_div_cancel₀ _ (pow_ne_zero 2 h.ne'), Coarse.Kit.interval, Real.volume_Icc,
    ← ENNReal.ofReal_mul (C_WB2_nonneg M.cp)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (le_max_right ..) t).trans ((le_max_right ..).trans (le_max_right ..)))

lemma rate_discount (M : Model V) (e : Sym2 V) (B : Coarse.Kit) :
    M.two * ENNReal.ofReal (M.rate e) ≤ M.bill B :=
  (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (M.rate_le _))).trans (M.two_le _)

end Model

end
end NewtonI.TwoChords
