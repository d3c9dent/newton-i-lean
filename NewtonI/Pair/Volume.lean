import NewtonI.Laws.Product
import NewtonI.Pair.Physical

/-! Newton-I §1.2. Small-set estimates from the original two-label law.
The horn below allows unbounded relative velocities. -/
open MeasureTheory ProbabilityTheory Metric Set Filter Function
open scoped ENNReal Topology Classical
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192
variable {n : ℕ}

namespace Pair
def ballC : ℝ := (4/3:ℝ) * Real.pi
lemma ballC_pos : 0 < ballC := by unfold ballC; positivity

lemma vol_pow3 {M : ℝ} (hM : 0 ≤ M) :
    volume {v : R3 | ‖v‖^3 ≤ M} = ENNReal.ofReal (ballC*M) := by
  let r := M^((1:ℝ)/3)
  have hr : 0 ≤ r := by unfold r; positivity
  have he : r^3 = M := by
    unfold r
    rw [← Real.rpow_mul_natCast hM]
    norm_num
  have hset : {v : R3 | ‖v‖^3 ≤ M} = closedBall 0 r := by
    ext v
    rw [mem_closedBall,dist_zero_right,mem_ofPred_eq,← he]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) hr (by norm_num)
  rw [hset,ColdMeanField.volume_closedBall_R3 0 hr,he]
  rfl

lemma radial_square {R : ℝ} (hR : 0 < R) :
    (∫ x in ball (0:R3) R, (‖x‖^2)⁻¹) = 4*Real.pi*R := by
  rw [ColdMeanField.setIntegral_ball_fun_norm hR.le (fun r => (r^2)⁻¹)]
  have h : (∫ t in (0:ℝ)..R, t ^ 2 * (t ^ 2)⁻¹) = ∫ _t in (0:ℝ)..R, (1:ℝ) := by
    rw [intervalIntegral.integral_of_le hR.le,intervalIntegral.integral_of_le hR.le]
    exact setIntegral_congr_fun measurableSet_Ioc
      (fun t ht => mul_inv_cancel₀ (pow_ne_zero 2 ht.1.ne'))
  rw [h,intervalIntegral.integral_const]
  simp

lemma radial_square_integrable {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : R3 => (‖x‖^2)⁻¹) (ball 0 R) := by
  by_contra h
  have he := radial_square hR
  rw [integral_undef h] at he
  have : 0 < 4*Real.pi*R := by positivity
  exact this.ne he

def horn (R M : ℝ) : Set PhasePoint :=
  {z | z.1 ∈ ball 0 R ∧ ‖z.2‖^3 ≤ M * (‖z.1‖^2)⁻¹}

lemma horn_meas (R M : ℝ) : MeasurableSet (horn R M) :=
  (measurable_fst measurableSet_ball).inter (measurableSet_le
    (measurable_snd.norm.pow_const 3) (measurable_const.mul (measurable_fst.norm.pow_const 2).inv))

lemma horn_volume {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) :
    volume (horn R M) = ENNReal.ofReal ((ballC*M)*(4*Real.pi*R)) := by
  change (volume.prod volume) (horn R M) = _
  rw [Measure.prod_apply (horn_meas _ _)]
  have he (x : R3) : volume (Prod.mk x ⁻¹' horn R M) =
      (ball (0:R3) R).indicator
        (fun y => ENNReal.ofReal ((ballC*M)*(‖y‖^2)⁻¹)) x := by
    by_cases hx : x ∈ ball 0 R
    · rw [indicator_of_mem hx]
      have heq : Prod.mk x ⁻¹' horn R M = {v : R3 | ‖v‖^3 ≤ M * (‖x‖^2)⁻¹} := by
        ext v; simp only [horn,mem_preimage,mem_ofPred_eq,hx,true_and]
      rw [heq,vol_pow3 (by positivity),mul_assoc]
    · have heq : Prod.mk x ⁻¹' horn R M = ∅ := by ext v; simp only [horn,mem_preimage,mem_ofPred_eq,hx,false_and,notMem_empty]
      rw [heq,measure_empty,indicator_of_notMem hx]
  simp_rw [he]
  have hp := ballC_pos
  rw [lintegral_indicator measurableSet_ball,← ofReal_integral_eq_lintegral_ofReal
    ((radial_square_integrable hR).const_mul (ballC*M))
    (Eventually.of_forall (fun _ => by positivity)),integral_const_mul,radial_square hR]

end Pair

namespace VP.Picard.Initial
variable (I : Initial)

theorem μ_le_volume {A : Set PhasePoint} (ha : MeasurableSet A) :
    I.μ A ≤ ENNReal.ofReal I.F * volume A := by
  rw [μ,phaseDensity,withDensity_apply _ ha]
  apply (setLIntegral_mono' (g:=fun _ => ENNReal.ofReal I.F) ha
    (fun z _ => ENNReal.ofReal_le_ofReal (I.F_le z))).trans
  rw [setLIntegral_const]

theorem pair_law {i j : Fin n} (h : i ≠ j) :
    MeasurePreserving (fun x => (x i,x j)) (I.iid n) (I.μ.prod I.μ) := by
  have hi := I.iid_eval i
  have hj := I.iid_eval j
  refine ⟨hi.measurable.prodMk hj.measurable,?_⟩
  have hi' : IndepFun (fun x => x i) (fun x => x j) (I.iid n) := (product_indep I.μ n).indepFun h
  rw [IndepFun.map_prod_eq_prod_map_map hi.measurable.aemeasurable hj.measurable.aemeasurable
    hi',hi.map_eq,hj.map_eq]

theorem difference_bound {i j : Fin n} (h : i ≠ j) {A : Set PhasePoint} (ha : MeasurableSet A) :
    I.iid n {x | x i - x j ∈ A} ≤ ENNReal.ofReal I.F * volume A := by
  let B := {p : PhasePoint × PhasePoint | p.1 - p.2 ∈ A}
  have hb : MeasurableSet B := (measurable_fst.sub measurable_snd) ha
  change I.iid n ((fun x => (x i,x j)) ⁻¹' B) ≤ _
  rw [(I.pair_law h).measure_preimage hb.nullMeasurableSet,Measure.prod_apply_symm hb]
  refine (lintegral_mono (g:=fun _ => ENNReal.ofReal I.F * volume A) (fun y => ?_)).trans
    (by rw [lintegral_const,measure_univ,mul_one])
  have hp : MeasurePreserving (fun x => x - y) (volume : Measure PhasePoint) volume :=
    (measurePreserving_sub_right volume y.1).prod (measurePreserving_sub_right volume y.2)
  exact (I.μ_le_volume (hp.measurable ha)).trans_eq (by
    rw [hp.measure_preimage ha.nullMeasurableSet])

/-- Only the off-diagonal pairs are counted. -/
theorem union_pairs {β : ℝ} (hb : 0 ≤ β) {A : Fin n → Fin n → Set (State n)}
    (h : ∀ i j, i ≠ j → (I.iid n).real (A i j) ≤ β) :
    (I.iid n).real {x | ∃ i j, i ≠ j ∧ x ∈ A i j} ≤ (n:ℝ)^2 * β := by
  let E (i j : Fin n) := {x | i ≠ j ∧ x ∈ A i j}
  have he : {x | ∃ i j, i ≠ j ∧ x ∈ A i j} = ⋃ i, ⋃ j, E i j := by
    ext x; simp [E]
  rw [he]
  apply (measureReal_iUnion_fintype_le _).trans
  have he' (i j : Fin n) : (I.iid n).real (E i j) ≤ β := by
    by_cases hij : i = j
    · simpa [E,hij] using hb
    · exact (measureReal_mono (show E i j ⊆ A i j from fun _ hx => hx.2)).trans (h i j hij)
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, β := Finset.sum_le_sum fun i _ =>
      (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => he' i j)
    _ = _ := by simp; ring

end VP.Picard.Initial
end
end NewtonI
