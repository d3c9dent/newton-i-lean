import CoulombR3.Section3.VolumePoint
import CoulombR3.Section3.Vol
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


variable {N T R c a A r u q t y s p d : ℝ} {z z' : PhasePoint}


def speed (N : ℝ) (u : R3) := if u = 0 then N ^ (-(1/3:ℝ)) else ‖u‖

/-- Bridge alternative of §3.8, with the position and velocity scales
coupled at the representative, including the bottom velocity bin. -/
def bridgeScale (N d R : ℝ) (z : PhasePoint) :=
  max ‖z.2‖ (max (N ^ (-(1/3:ℝ))) ((boxScaleP0 N d + ‖z.1‖)/(R+4)))

lemma bridgeScale_pos (h : 0 < N) (d R : ℝ) (z : PhasePoint) :
    0 < bridgeScale N d R z :=
  (Real.rpow_pos_of_pos h _).trans_le ((le_max_left ..).trans (le_max_right ..))

/-- On a negative mark the spatial translation can cancel the initial
separation. Retain the drift as a second lower bound for the radius.
The truncation at one is inactive on the physical interval. -/
def bridgeReach (j : RoughPin) :=
  max ‖j.2.1‖ (min 1 |min j.1 0| * ‖j.2.2‖)

lemma reach_pos (j : RoughPin) : ‖j.2.1‖ ≤ bridgeReach j := le_max_left ..

lemma reach_nn (j : RoughPin) : 0 ≤ bridgeReach j := (norm_nonneg _).trans (reach_pos _)

def bridge (N d R a T : ℝ) (j : RoughPin) :=
  if j ∈ FreePin.box a T (R+4) then
    ENNReal.ofReal ((Real.log N * (boxScaleP0 N d + bridgeReach j)^3 * bridgeScale N d R j.2)⁻¹) else 0

def bridgeFee (T a R A : ℝ) := 8*(R+4)^4*markFee T a R A
def surcharge (N d T a R A : ℝ) := bridgeFee T a R A * Real.log N ^ 2 * N^(12*d)

lemma box_meas (a T R : ℝ) : MeasurableSet (FreePin.box a T R) :=
  measurableSet_Icc.prod
    (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet)

lemma bridge_meas (N d R a T : ℝ) : Measurable (bridge N d R a T) := by
  unfold bridge bridgeScale bridgeReach
  exact Measurable.ite (box_meas ..)
    (by apply Measurable.ennreal_ofReal; fun_prop) measurable_const

lemma bridge_fin (N d R a T : ℝ) (j : RoughPin) : bridge N d R a T j ≠ ⊤ := by
  unfold bridge; split <;> simp

lemma speed_pos (h : 0 < N) (u : R3) : 0 < speed N u := by
  unfold speed; split
  · positivity
  exact norm_pos_iff.mpr ‹_›

lemma bridge_ratio (p : 1 ≤ N) (hp : 0 ≤ d) (h : N ^ (-(1/2:ℝ)-d) ≤ r)
    (qp : 0 < q) (rp : 1 ≤ R) (yp : 0 ≤ y)
    (x : boxScaleP0 N d + y ≤ (R+4)*(r+boxScaleP0 N d))
    (sp : 0 ≤ s) (b : s ≤ (R+4)*q) :
    (boxScaleP0 N d + y)^3 * s ≤ 8*(R+4)^4 * N^(12*d) * (r^3*q) := by
  have pn : 0 < N := by linarith
  have x' := boxScaleP0_pos (d:=d) pn
  have r' := (Real.rpow_pos_of_pos pn _).trans_le h
  have r₁ : 0 < R := by linarith
  have t := (div_le_iff₀ (by positivity : 0 < r^3)).mp (bridge_scale_cube_ratio p hp h)
  calc
    _ ≤ ((R+4)*(r+boxScaleP0 N d))^3 * ((R+4)*q) := by gcongr
    _ = ((r+boxScaleP0 N d)^3) * ((R+4)^4*q) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (R+4)^4*q)).trans_eq (by ring)

lemma compare_price {X Y L D M : ℝ} (h : 0 < X) (g : 0 < Y) (p : 0 < L) (b : 0 < M)
    (e : Y ≤ D*X) :
    M * L / X ≤ D * M * L^2 * (L*Y)⁻¹ := by
  field_simp
  linarith

end
end CoulombR3.Section3.TreeVolume
