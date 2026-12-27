import CoulombR3.Section3.VolumeFuse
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


variable {U : Pins.Calibration} {ν : ℝ}

def slowRad (U : Pins.Calibration) (R : ℝ) := (R+2)*R*U.Cq
def slowBox (a T N ν X : ℝ) : Set RoughPin :=
  {j | j.1 ∈ Icc (-a) T ∧ ‖j.2.1‖ + ‖j.2.2‖ ≤ X*slowScale N ν}
def slowHeight (N ν : ℝ) := N^(4/3+8*ν)
def slowPin (a T N ν X : ℝ) (j : RoughPin) :=
  if j ∈ slowBox a T N ν X then ENNReal.ofReal (slowHeight N ν) else 0

lemma slowRad_pos (U : Pins.Calibration) (r : 0 < R) : 0 < slowRad U R := by
  have h := zero_lt_one.trans_le U.hq
  unfold slowRad; positivity

lemma slowBox_meas (a T N ν X : ℝ) : MeasurableSet (slowBox a T N ν X) :=
  by unfold slowBox; measurability

lemma slow_meas (a T N ν X : ℝ) : Measurable (slowPin a T N ν X) :=
  Measurable.ite (slowBox_meas ..) measurable_const measurable_const

lemma slow_fin (a T N ν X : ℝ) (j : RoughPin) : slowPin a T N ν X j ≠ ⊤ := by
  unfold slowPin; split <;> simp

lemma pow_mix (p : 0 < N) (ν : ℝ) :
    N^3 * (slowScale N ν)^6 = N^(4/3+6*ν) * N^(-(1/3:ℝ)) := by
  unfold slowScale
  rw [←Real.rpow_natCast,←Real.rpow_mul_natCast p.le,←Real.rpow_add p,←Real.rpow_add p]
  push_cast; ring_nf

lemma slow_lower (p : 0 < N) (h : compactSlow U N ν r q) (x : 0 < r)
    (y : N^(-(1/3:ℝ)) ≤ q) :
    1 ≤ U.Θ^3 * N^(4/3+6*ν) * (r^3*q) := by
  have t := U.ht
  calc
    _ ≤ (U.Θ*(N*r*slowScale N ν^2))^3 := one_le_pow₀ h.1
    _ = U.Θ^3 * (N^3*slowScale N ν^6) * r^3 := by ring
    _ = U.Θ^3 * N^(4/3+6*ν) * (r^3*N^(-(1/3:ℝ))) := by rw [pow_mix p]; ring
    _ ≤ _ := by gcongr

def SlowOK (U : Pins.Calibration) (N R ν T a A : ℝ) :=
  markFee T a R A * U.Θ^3 * Real.log N ≤ N^(2*ν)

lemma slow_ok (U : Pins.Calibration) (r : 0 < R) (v : 0 < ν) (tp : 0 < T)
    (ap : 0 < a) (p : 0 < A) : ∀ᶠ N in atTop, SlowOK U N R ν T a A := by
  filter_upwards [eventually_log_lt_power (show 0 < 2*ν by positivity)
    (mul_pos (markFee_pos tp ap r p) (pow_pos U.ht 3))] with N h
  exact h.le

lemma Mark.slow (m : Mark N R z) (tp : 0 < T) (ap : 0 < a) (p : 0 < A)
    (g : SlowOK U N R ν T a A) (h : compactSlow U N ν ‖z.1‖ (scale N z)) (s t : ℝ) :
    rate N a (blockLen T N) A s (t,z) ≤ ENNReal.ofReal (slowHeight N ν) := by
  refine (m.point tp ap p s t).trans (ENNReal.ofReal_le_ofReal ?_)
  have q := m.qp
  have r := m.pos
  have n := m.npos
  have l := log_pos_of_three_le m.big
  have b := markFee_pos tp ap m.rpos p
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ _ := le_mul_of_one_le_right (by positivity : 0 ≤ markFee T a R A * Real.log N)
      (slow_lower n h r m.low)
    _ = (markFee T a R A * U.Θ^3 * Real.log N) * N^(4/3+6*ν) * (‖z.1‖^3*scale N z) := by ring
    _ ≤ N^(2*ν) * N^(4/3+6*ν) * (‖z.1‖^3*scale N z) := by gcongr; exact g
    _ = _ := by rw [←Real.rpow_add n]; unfold slowHeight; ring_nf

end
end CoulombR3.Section3.TreeVolume
