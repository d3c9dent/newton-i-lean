import NewtonI.Binary.Grid
import NewtonI.Binary.Shell

/-! First entry in the binary annulus. The Borel exceptional set here is
slightly larger than a first-entry event. Its phase volume has the same
uniform power (l:binaryvolume). -/
open MeasureTheory Set Metric Function Filter
open scoped Topology ENNReal
open CoulombR3.Section1
namespace NewtonI.Binary
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192

def watchConst (B : NewtonBackground) (M : ℝ) :=
  (Pair.ballC * centreBound B M ^ 3)^2 *
    ((Pair.ballC*(8*Pair.energyC B.L0*W B.L0)) * (Pair.ballC*4^3))
def riskConst (B : NewtonBackground) (M : ℝ) :=
  (W B.L0 + 1)*watchConst B M

lemma watchConst_nn (B : NewtonBackground) (M : ℝ) : 0 ≤ watchConst B M := by
  have := Pair.energyC_pos B.L0
  have := W_pos B.L0
  have := Pair.ballC_pos
  unfold watchConst; positivity
lemma riskConst_nn (B : NewtonBackground) (M : ℝ) : 0 ≤ riskConst B M :=
  mul_nonneg (by have := W_pos B.L0; positivity) (watchConst_nn B M)

namespace Setup
variable (D : Setup) {x : Two} {M b : ℝ}

def watch (b M : ℝ) := box D.S (closedBall (0:PhasePoint) (centreBound D.B M))
  (annulus D.R (Pair.energyC D.B.L0*b^2))
def risk (b M : ℝ) := ⋃ j : Fin (probes D.B b),
  D.atTime (grid D.B b j) ⁻¹' D.watch b M

theorem watch_meas (b M : ℝ) : MeasurableSet (D.watch b M) :=
  box_meas _ measurableSet_closedBall (annulus_meas _ _)
theorem risk_meas (hb : 0 < b) (M : ℝ) : MeasurableSet (D.risk b M) :=
  MeasurableSet.iUnion fun j => (D.fixed_cont (grid_mem D.B hb j)).measurable (D.watch_meas b M)

theorem risk_of_hit (hb : 2 ≤ b) (hR : D.R = threshold b) (hi : D.input b M x)
    (hh : D.hits x) : x ∈ D.risk b M := by
  obtain ⟨j,hj,hl,he⟩ := D.detection hb hR hi hh
  refine mem_iUnion.mpr ⟨j,?_,hj,hl,he⟩
  rw [mem_closedBall,dist_zero_right]
  exact D.centre_bound hi.1 (grid_mem D.B (by linarith) j)

theorem watch_volume (hb : 2 ≤ b) (hR : D.R = threshold b) (hm : 0 < M) :
    volume (D.watch b M) ≤ ENNReal.ofReal (watchConst D.B M * D.S^6 / b^48) := by
  have hb' : 0 < b := by linarith
  have hp := Pair.energyC_pos D.B.L0
  have hs := D.hs
  have hv := annulus_volume D.hr (by positivity : 0 ≤ Pair.energyC D.B.L0*b^2)
    (vel_pos D.B.L0 hb').le (hR.symm ▸ vel_sq D.B.L0 (show 1 ≤ b by linarith))
  rw [watch,box_volume D.hs measurableSet_closedBall (annulus_meas _ _),
    phase_ball (centreBound_pos D.B hm).le]
  apply (mul_le_mul_right (mul_le_mul_right hv _) _).trans
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  rw [hR,threshold,vel,watchConst]
  field_simp
  ring

theorem risk_volume (hb : 2 ≤ b) (hR : D.R = threshold b) (hm : 0 < M) :
    volume (D.risk b M) ≤ ENNReal.ofReal (riskConst D.B M * D.S^6 / b^18) := by
  have hb' : 0 < b := by linarith
  apply (measure_iUnion_fintype_le volume
    (fun j => D.atTime (grid D.B b j) ⁻¹' D.watch b M)).trans
  apply (Finset.sum_le_sum (fun j _ =>
    (D.volume_le (grid_mem D.B hb' j) _).trans (D.watch_volume hb hR hm))).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have := watchConst_nn D.B M
  apply (mul_le_mul_of_nonneg_right (probes_bound D.B (by linarith : 1 ≤ b))
    (by positivity : 0 ≤ watchConst D.B M * D.S^6 / b^48)).trans
  rw [riskConst]
  apply le_of_eq
  field_simp

end Setup
end
end NewtonI.Binary
