import CoulombR3.Section3.CountPin
import CoulombR3.Section2.ClassicalInitial
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Start
open Section1 Section2 SimpleGraph Counting
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : ExtendedBackground}


def vK := 32 * unitBallVolumeR3
lemma vnn : 0 ≤ vK := mul_nonneg (by norm_num) unitBallVolumeR3_nonneg

lemma inverse_square (_hR : 0 < R) :
    FreePin.V R ≤ ENNReal.ofReal (vK * R) := by
  let s := fun i : ℕ => FreePin.ann (1/(i+1:ℝ)) R
  have mono : Monotone s := by
    intro i j hij x hx
    refine ⟨le_trans ?_ hx.1,hx.2⟩
    gcongr
  have cover : FreePin.ball R ≤ᵐ[volume] (⋃ i, s i) := by
    filter_upwards [show ∀ᵐ x : R3 ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
    intro hr
    obtain ⟨i,hi⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
    exact mem_iUnion.mpr ⟨i,hi.le,by simpa [FreePin.ball] using hr⟩
  unfold FreePin.V
  refine (lintegral_mono_set' cover).trans ?_
  rw [setLIntegral_iUnion_of_directed _ mono.directed_le]
  apply iSup_le
  intro i
  by_cases hi : 1/(i+1:ℝ) ≤ R
  · exact FreePin.S_two (by positivity) hi
  have e : s i = ∅ := Set.eq_empty_of_forall_notMem (fun x hx => hi (hx.1.trans hx.2))
  rw [e]; simp

def Y (N A : ℝ) (z : PhasePoint) :=
  (A * ‖z.1‖^2 * FreePin.q N ‖z.1‖ ‖z.2‖ ^ 2)⁻¹

def tail (N A t : ℝ) (z : PhasePoint) : ℝ≥0∞ :=
  if t^2 ≤ Y N A z then ENNReal.ofReal (Y N A z) else 0

lemma y_meas (N A : ℝ) : Measurable (Y N A) := by unfold Y FreePin.q; fun_prop
lemma tail_meas (N A t : ℝ) : Measurable (tail N A t) :=
  Measurable.ite (measurableSet_le measurable_const (y_meas N A)) (y_meas N A).ennreal_ofReal
    measurable_const

lemma y_nn (ha : 0 < A) (N : ℝ) (z : PhasePoint) : 0 ≤ Y N A z := by unfold Y; positivity

def K (A R : ℝ) := R^2 / A

lemma majorant (hR : 1 ≤ R) (ha : 0 < A) {x v : R3}
    (hv : ‖v‖ ≤ R) (ne : v ≠ 0) :
    Y N A (x,v) ≤ K A R * (‖x‖^2)⁻¹ * (‖v‖^2)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx,Y]
  have t := FreePin.velocity_sq (N:=N) (norm_pos_iff.mpr hx) (norm_pos_iff.mpr ne) hR hv
  unfold Y K
  dsimp
  rw [mul_inv_rev]
  refine (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (A * ‖x‖^2)⁻¹)).trans (le_of_eq ?_)
  rw [mul_inv_rev,div_eq_mul_inv]; ring

end
end CoulombR3.Section3.Start
