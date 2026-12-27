import NewtonI.TV.Variational
import NewtonI.TV.Domination

/-! A finite-N marginal estimate for any symmetric subprobability
with the stated domination, with constants independent of the test. -/
open MeasureTheory Set Filter Function
open scoped ENNReal Classical
namespace NewtonI
noncomputable section
set_option maxHeartbeats 800000
variable {X : Type*} [MeasurableSpace X] {n k : ℕ}

namespace Blocks

theorem marginal (R : Measure X) [IsProbabilityMeasure R] {P : Measure (Fin n → X)}
    [IsFiniteMeasure P] (hp : P.real univ ≤ 1)
    {C η : ℝ} (hc : 1 ≤ C) (hη : 0 < η) (hnη : 1 ≤ (n:ℝ)*η)
    (hd : P ≤ ENNReal.ofReal (Real.exp (C*n*η)) • product R n)
    (he : ∀ σ : Perm n, MeasurePreserving (permute σ) P P)
    (hk : 1 ≤ k) (hkn : k ≤ n) {A : Set (Fin k → X)} (ha : MeasurableSet A) :
    |P.real (first hkn ⁻¹' A) - P.real univ * (product R k).real A| ≤
      Real.sqrt (32*C*k*η) := by
  let m := n/k
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.div_pos hkn hk)
  have hm' : m*k ≤ n := Nat.div_mul_le_self _ _
  let d := P.real (first hkn ⁻¹' A) - P.real univ * (product R k).real A
  have hx := measureReal_mono (μ:=P) (subset_univ (first hkn ⁻¹' A))
  have hx0 : 0 ≤ P.real (first hkn ⁻¹' A) := measureReal_nonneg
  have hr : P.real univ * (product R k).real A ≤ P.real univ :=
    mul_le_of_le_one_right measureReal_nonneg (prob_real_le _ _)
  have hr' : 0 ≤ P.real univ * (product R k).real A :=
    mul_nonneg measureReal_nonneg measureReal_nonneg
  have hb : |d/4| ≤ 1/2 := by unfold d; rw [abs_le]; constructor <;> linarith
  have ht := score_bound R hd he hm' hkn ha hb
  have hc' : 0 < C := by linarith
  have hmain : (m:ℝ) * (d^2/8) ≤ 2*(C*n*η) := by
    have hi : d^2/8 ≤ d/4 * d - P.real univ * (2*(d/4)^2) := by
      nlinarith [mul_le_of_le_one_left (show 0 ≤ 2*(d/4)^2 by positivity) hp]
    have hg : 1 ≤ C*(n*η) := one_le_mul_of_one_le_of_one_le hc hnη
    apply (mul_le_mul_of_nonneg_left hi hm.le).trans (ht.trans ?_)
    have ht' : P.real univ * (C*n*η) ≤ C*n*η := mul_le_of_le_one_left (by positivity) hp
    linarith
  apply Real.abs_le_sqrt
  apply (mul_le_mul_iff_right₀ hm).mp
  change (m:ℝ) * d^2 ≤ _
  have ht' := mul_le_mul_of_nonneg_left (count hk hkn) (show 0 ≤ C * η by positivity)
  change C * η * n ≤ C * η * (2 * k * (m:ℝ)) at ht'
  linarith

end Blocks

theorem abs_le_of_events {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {u : ℝ}
    (h : ∀ A, MeasurableSet A → P.real A - Q.real A ≤ u) : tv P Q ≤ u := by
  refine tv_le fun A ha => abs_sub_le_iff.mpr ⟨h A ha,?_⟩
  have he := h Aᶜ ha.compl
  rw [measureReal_compl ha,measureReal_compl ha,probReal_univ,probReal_univ] at he
  linarith

namespace Density
variable (D G : Density) {η : ℝ} (hη : 0 ≤ η)
include hη

lemma mix_tensor_lower (x : Particles.State k) :
    (1 - (k:ℝ)*η) * D.tensor x ≤ (D.mix G hη).tensor x := by
  have hc : 1 - (k:ℝ)*η ≤ (1/(1+η))^k := by
    clear x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_right ih (show 0 ≤ 1/(1+η) by positivity))
      field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg η),sq_nonneg η]
  apply (mul_le_mul_of_nonneg_right hc (D.tensor_nn x)).trans
  have hp : (1/(1+η))^k * D.tensor x = ∏ i, (1/(1+η))*D.f (x i) := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]; rfl
  rw [hp]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (D.nn _)) (fun i _ => ?_)
  change _ ≤ (D.f (x i) + η * G.f (x i))/(1+η)
  rw [mul_comm,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hη (G.nn _))) (by positivity)

theorem mix_tv (k : ℕ) :
    tv (product D.law k) (product (D.mix G hη).law k) ≤ min 1 ((k:ℝ)*η) := by
  refine le_min (tv_one _ _) (abs_le_of_events (fun A ha => ?_))
  have ht0 : (1 - (k:ℝ)*η) * (product D.law k).real A ≤ (product (D.mix G hη).law k).real A := by
    rw [D.product_real ha,(D.mix G hη).product_real ha,← integral_const_mul]
    exact setIntegral_mono_on ((D.tensor_integrable k).integrableOn.const_mul _)
      (D.mix G hη |>.tensor_integrable k |>.integrableOn) ha (fun x _ => D.mix_tensor_lower G hη x)
  have ht1 := mul_le_of_le_one_right (show 0 ≤ (k:ℝ)*η by positivity)
    (prob_real_le (product D.law k) A)
  linarith

end Density
end
end NewtonI
