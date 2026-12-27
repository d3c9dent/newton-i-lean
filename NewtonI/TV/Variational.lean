import NewtonI.TV.Test

/-! A bounded test argument for exchangeable subprobabilities. The
exponential majorant is tested against the product measure only. -/
open MeasureTheory Set Filter Function
open scoped ENNReal Classical
namespace NewtonI.Blocks
noncomputable section
set_option maxHeartbeats 800000
variable {X : Type*} [MeasurableSpace X]

theorem variational {P Q : Measure X} [IsFiniteMeasure P] {b : ℝ}
    (hd : P ≤ ENNReal.ofReal (Real.exp b) • Q)
    {F H : X → ℝ} (hf : Integrable F P) (hh : Integrable H Q)
    (h1 : ∫ x, H x ∂Q = 1) (h : ∀ x, Real.exp (F x) ≤ H x) :
    ∫ x, F x ∂P ≤ P.real univ * b + 1 := by
  have hi := hh.smul_measure (ENNReal.ofReal_ne_top (r:=Real.exp b))
  have hm := hi.mono_measure hd
  have hq := integral_mono_measure hd
    (Eventually.of_forall (fun x => (Real.exp_pos _).le.trans (h x))) hi
  rw [integral_smul_measure,h1,ENNReal.toReal_ofReal (Real.exp_pos b).le,smul_eq_mul,
    mul_one] at hq
  have hs (x : X) : F x ≤ b + Real.exp (-b) * H x := by
    have hh' := mul_le_mul_of_nonneg_left (h x) (Real.exp_pos (-b)).le
    rw [← Real.exp_add] at hh'
    linarith [Real.add_one_le_exp (-b + F x)]
  apply (integral_mono hf ((integrable_const b).add (hm.const_mul (Real.exp (-b)))) hs).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const b) (hm.const_mul (Real.exp (-b))),integral_const,
    integral_const_mul,smul_eq_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]))

variable {n m k : ℕ}
def multi (h : m*k ≤ n) (A : Set (Fin k → X)) (r a : ℝ) (x : Fin n → X) :=
  ∏ j, tilt A r a (block h x j)

lemma multi_integral (R : Measure X) [IsProbabilityMeasure R] (h : m*k ≤ n)
    {A : Set (Fin k → X)} (ha : MeasurableSet A) (a : ℝ) :
    Integrable (multi h A ((product R k).real A) a) (product R n) ∧
    (∫ x, multi h A ((product R k).real A) a x ∂product R n) = 1 := by
  let g := tilt A ((product R k).real A) a
  let G (z : Fin m → Fin k → X) := ∏ j, g (z j)
  have hp := independent_blocks R h
  have hm : Measurable G := Finset.measurable_fun_prod _ fun j _ =>
    (tilt_meas ha _ _).comp (measurable_pi_apply j)
  have hgi : Integrable G (product (product R k) m) :=
    Integrable.fintype_prod_dep (μ:=fun _ : Fin m => product R k)
      (f:=fun _ => g) (fun _ => tilt_integrable ha _ _)
  refine ⟨(hp.integrable_comp hm.aestronglyMeasurable).mpr hgi,
    (integral_preserved hp hm).trans ?_⟩
  change (∫ x : Fin m → Fin k → X, ∏ j, g (x j) ∂Measure.pi (fun _ => product R k)) = 1
  rw [integral_fintype_prod_eq_pow,show (∫ y, g y ∂product R k) = 1 from
    integral_tilt (product R k) ha a,one_pow]

theorem score_bound (R : Measure X) [IsProbabilityMeasure R] {P : Measure (Fin n → X)}
    [IsFiniteMeasure P] {b : ℝ} (hd : P ≤ ENNReal.ofReal (Real.exp b) • product R n)
    (he : ∀ σ : Perm n, MeasurePreserving (permute σ) P P)
    (h : m*k ≤ n) (hk : k ≤ n) {A : Set (Fin k → X)} (ha : MeasurableSet A)
    {a : ℝ} (ha' : |a| ≤ 1/2) :
    (m:ℝ) * (a * (P.real (first hk ⁻¹' A) - P.real univ * (product R k).real A)
      - P.real univ * (2*a^2)) ≤ P.real univ * b + 1 := by
  let r := (product R k).real A
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,prob_real_le _ _⟩
  let A' (j : Fin m) := {x : Fin n → X | block h x j ∈ A}
  have hA (j) : MeasurableSet (A' j) := block_measurable h j ha
  let F (j : Fin m) := score (A' j) r a
  have hf (j) : Integrable (F j) P := score_integrable (hA j) r a
  have heq (j) : ∫ x, F j x ∂P = a * (P.real (first hk ⁻¹' A) - P.real univ * r)
      - P.real univ * (2*a^2) := by
    rw [show F j = score (A' j) r a from rfl,integral_score (hA j),
      show P.real (A' j) = _ from exchange he h hk j ha]
  have hi := multi_integral R h ha a
  have hl : ∀ x : Fin n → X, Real.exp (∑ j, F j x) ≤ multi h A r a x := by
    intro x
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_
    intro j _
    have hs := tilt_bound A hr ha' (block h x j)
    have e : F j x = score A r a (block h x j) := by
      by_cases hj : block h x j ∈ A
      · simp [F,score,shift,A',hj]
      · simp [F,score,shift,A',hj]
    rwa [e]
  have hh := variational hd (integrable_finsetSum _ (fun j _ => hf j)) hi.1 hi.2 hl
  rw [integral_finsetSum _ (fun j _ => hf j)] at hh
  simp_rw [heq] at hh
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh

end
end NewtonI.Blocks
