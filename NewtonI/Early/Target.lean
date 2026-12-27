import NewtonI.Early.Energy

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Early
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Binary Physical Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t s τ ε : ℝ}
  {n : ℕ} {D : Setup} {x y : Two} {I : NewtonBackground} {err : ℝ} {h : 0 < err}
open Descent

def ringSet (m p q M : ℝ) : Set PhasePoint :=
  {z | p/2 ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 16*p ∧ |Pair.energy m z.1 z.2| ≤ (M*q)^2}

lemma ring_meas (m p q M : ℝ) : MeasurableSet (ringSet m p q M) := by
  have hf : Measurable (fun z : PhasePoint => |Pair.energy m z.1 z.2|) := by
    unfold Pair.energy; fun_prop
  exact (measurableSet_le measurable_const measurable_fst.norm).inter
    ((measurableSet_le measurable_fst.norm measurable_const).inter (measurableSet_le hf measurable_const))

def window (m p q M K : ℝ) := Binary.box 1 (closedBall (0:PhasePoint) K) (ringSet m p q M)
lemma window_meas (m p q M K : ℝ) : MeasurableSet (window m p q M K) :=
  Binary.box_meas _ measurableSet_closedBall (ring_meas ..)

lemma shell_cap (hm : 0 < m) (hp : 0 < p) (hM : 0 ≤ M) (hq : 0 ≤ q) (h : q ≤ fall m p)
    (ha : p/2 ≤ a) :
    4*m*a⁻¹ + 2*(M*q)^2 ≤ (4*(M+1)*fall m p)^2 := by
  have h₁ := mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hp) ha) (by positivity : 0 ≤ 4*m)
  rw [inv_div,div_eq_mul_inv] at h₁
  have h₂ := pow_le_pow_left₀ (mul_nonneg hM hq) (mul_le_mul_of_nonneg_left h hM) 2
  have u : 8 + 2*M^2 ≤ (4*(M+1))^2 := by nlinarith
  rw [mul_pow M (fall m p)] at h₂
  rw [mul_pow (4*_)]
  apply le_trans _ (mul_le_mul_of_nonneg_right u (sq_nonneg _))
  rw [fall_sq hm.le hp] at h₂ ⊢
  linarith only [h₁,h₂]

def ringPrice (M : ℝ) := Pair.ballC^2 * 16^3 * 32 * (M+1) * M^2
lemma ring_volume (hm : 0 < m) (hp : 0 < p) (hM : 0 ≤ M) (hq : 0 ≤ q) (h : q ≤ fall m p) :
    volume (ringSet m p q M) ≤ ENNReal.ofReal (ringPrice M * p^3 * q^2 * fall m p) := by
  let V := Pair.ballC * (4*(2*(M*q)^2)*(4*(M+1)*fall m p))
  have z := Pair.ballC_pos
  have f : 0 ≤ fall m p := Real.sqrt_nonneg _
  have v : 0 ≤ V := by unfold V; positivity
  let S := closedBall (0:R3) (16*p)
  rw [Measure.volume_eq_prod,Measure.prod_apply (ring_meas ..)]
  apply (lintegral_mono (g:=S.indicator fun _ => ENNReal.ofReal V) ?_).trans
  · rw [lintegral_indicator measurableSet_closedBall,setLIntegral_const,
      ColdMeanField.volume_closedBall_R3 _ (by positivity),← ENNReal.ofReal_mul v]
    exact le_of_eq (congrArg ENNReal.ofReal (by unfold V ringPrice Pair.ballC; ring))
  intro y
  by_cases r : p/2 ≤ ‖y‖ ∧ ‖y‖ ≤ 16*p
  · have hy : y ∈ S := by simpa [S,dist_zero_right] using r.2
    rw [indicator_of_mem hy]
    apply le_trans _ (Binary.shell_volume (by positivity) (by positivity) (by positivity)
      (shell_cap hm hp hM hq h r.1))
    apply measure_mono
    intro x hx
    have w : |Pair.energy m y x| ≤ (M*q)^2 := hx.2.2
    change |‖x‖^2 - 4*m*‖y‖⁻¹| ≤ 2*(M*q)^2
    rw [Pair.energy,abs_le] at w
    rw [abs_le]; constructor <;> linarith
  have z' : Prod.mk y ⁻¹' ringSet m p q M = ∅ :=
    eq_empty_of_forall_notMem (fun _ h => r ⟨h.1,h.2.1⟩)
  change volume (Prod.mk y ⁻¹' ringSet m p q M) ≤ _
  rw [z',measure_empty]; exact bot_le

def feeBox (M K : ℝ) := (Pair.ballC*K^3)^2 * ringPrice M

lemma box_volume (hm : 0 < m) (hp : 0 < p) (hM : 0 ≤ M) (hk : 0 ≤ K)
    (hq : 0 ≤ q) (h : q ≤ fall m p) :
    volume (window m p q M K) ≤ ENNReal.ofReal (feeBox M K * p^3 * q^2 * fall m p) := by
  rw [window,Binary.box_volume (by norm_num : (0:ℝ)<1) measurableSet_closedBall
    (ring_meas ..),one_pow,ENNReal.ofReal_one,one_mul,phase_ball hk]
  apply (mul_le_mul_right (ring_volume hm hp hM hq h) _).trans
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact le_of_eq (congrArg ENNReal.ofReal (by unfold feeBox; ring))
end
end NewtonI.Early

