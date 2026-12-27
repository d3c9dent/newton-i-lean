import NewtonI.Plain.Chords
import CoulombR3.Section3.PlainScale

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}

variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}
variable {δ : ℝ} {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)

def scopeX (bg : Background) {err : ℝ} (h : 0 < err) := |rangeX bg h|
def scopeV (bg : Background) {err : ℝ} (h : 0 < err) (C₀ : ℝ) := |ceilingV bg h + Real.sqrt C₀|

def box (bg : Background) {err : ℝ} (h : 0 < err) (C₀ : ℝ) (n : ℕ) :=
  Metric.closedBall (0 : R3) (scopeX bg h) ×ˢ
    Metric.closedBall (0 : R3) (scopeV bg h C₀ * (n:ℝ)^(dg bg err / 2))

lemma Picture.root (r : Picture P ch Mp C₀ C a δ D₀ f₀ t d z)
    (cal : Calibrated ch Mp C₀ a A.n) (m : Physical.Matches bg A A.n) :
    z.2 ∈ box bg h₀ C₀ A.n := by
  let w := r.seen.ready
  have e : z.2 = P.P.z (dial t z.1) t.x := r.seen.eq.root
  rw [e]
  obtain ⟨u,v⟩ := rootrange r.us.toPrefixOK m cal.cut (observe_light cal.speed r.us.toPrefixOK)
    (show dial t z.1 ∈ P.P.J from
      ⟨le_max_right ..,((w.fits w) t.x).trans (min_le_left ..)⟩) t.x
  refine ⟨Metric.mem_closedBall.mpr ?_,Metric.mem_closedBall.mpr ?_⟩
  · rw [dist_zero_right]
    exact u.trans (le_abs_self _)
  · rw [dist_zero_right]
    exact v.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg P.nn.le _))

def boxFee (bg : Background) {err : ℝ} (h : 0 < err) (C₀ : ℝ) :=
  ENNReal.ofReal (unitBallVolumeR3 * (scopeX bg h)^3) *
    ENNReal.ofReal (unitBallVolumeR3 * (scopeV bg h C₀)^3)

lemma box_volume (bg : Background) {err : ℝ} (h : 0 < err) (C₀ : ℝ) (n : ℕ) :
    volume (box bg h C₀ n) = boxFee bg h C₀ * power n (3*dg bg err/2) := by
  have e : 0 ≤ scopeV bg h C₀ := abs_nonneg _
  have x : 0 ≤ scopeX bg h := abs_nonneg _
  have u := unitBallVolumeR3_nonneg
  rw [box,Measure.volume_eq_prod,Measure.prod_prod,TreeVolume.ball_vol _ x,
    TreeVolume.ball_vol _ (by positivity),mul_pow,←mul_assoc,
    ENNReal.ofReal_mul (show 0 ≤ unitBallVolumeR3 * scopeV bg h C₀ ^ 3 by positivity),←mul_assoc,boxFee,FirstEquality.power]
  rw [← Real.rpow_mul_natCast (by positivity)]
  rw [show dg bg err / 2 * ((3:ℕ):ℝ) = 3 * dg bg err / 2 by push_cast;ring]

lemma box_fee_lt (bg : Background) {err : ℝ} (h : 0 < err) (C₀ : ℝ) :
    boxFee bg h C₀ ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

end
end NewtonI.Plain


