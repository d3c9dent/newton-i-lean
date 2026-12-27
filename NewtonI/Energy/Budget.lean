import NewtonI.Energy.Fluctuation
import NewtonI.Energy.IntegralBound

/-! Second moment bound for one symmetric event of uniform kinetic
concentration, with threshold η at zero and also for every increment. -/
open Set Function MeasureTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.NewtonBackground
open Energy Concentration Particles
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
variable (B : NewtonBackground) {t : ℝ} {n : ℕ} {η : ℝ}

lemma fluct_square (n : ℕ) (ht : t ∈ Icc 0 B.T) :
    Integrable (fun x => B.fluct t x ^ 2) (product B.seedLaw n) :=
  ((avg_l2 n (B.work_l2 ht)).sub (memLp_const (B.drift t))).integrable_sq

lemma disp_square (n : ℕ) :
    Integrable (fun x => B.displacement 0 x ^ 2) (product B.seedLaw n) :=
  ((avg_l2 n (B.half_l2 B.start_time)).sub (memLp_const (B.kin 0))).integrable_sq

lemma fluct_moment (hn : 0 < n) (ht : t ∈ Icc 0 B.T) :
    (∫ x, B.fluct t x^2 ∂product B.seedLaw n) ≤ B.powerC^2/n :=
  moment hn (B.work_meas t) (B.work_bound ht)

lemma fluct_spaceTime (hn : 0 < n) :
    spaceTime (product B.seedLaw n) B.T (fun u x => B.fluct u x^2) := by
  refine spaceTime_of_moments (C:=B.powerC^2/n) ((B.fluct_meas n).pow_const (2:ℕ))
    (fun _ ht => B.fluct_square n ht) ?_
  intro u hu
  simp only [Real.norm_eq_abs,abs_pow,sq_abs]
  exact B.fluct_moment hn hu

def kinBudget (x : State n) := B.displacement 0 x^2 + ∫ u in Icc 0 B.T, B.fluct u x^2
def kinCost := B.speedC^2 + B.powerC^2
def kinGood (n : ℕ) (η : ℝ) := {x : State n | B.kinBudget x ≤ η^2}

lemma kinBudget_nn (x : State n) : 0 ≤ B.kinBudget x :=
  add_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
lemma kinCost_nn : 0 ≤ B.kinCost := add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma kinGood_meas (n : ℕ) (η : ℝ) : MeasurableSet (B.kinGood n η) := by
  have hm : Measurable (fun x : State n => ∫ u in Icc 0 B.T, B.fluct u x^2) :=
    ((B.fluct_meas n).pow_const (2:ℕ)).stronglyMeasurable.integral_prod_left'.measurable
  exact measurableSet_le (((B.displacement_meas n 0).pow_const 2).add hm) measurable_const

lemma kinGood_symm (n : ℕ) (η : ℝ) : SymmetricEvent (B.kinGood n η) := by
  intro σ x
  simp only [kinGood,mem_ofPred_eq,kinBudget,B.fluct_symm,B.displacement_symm]

lemma fluct_total (hn : 0 < n) :
    Integrable (fun x => ∫ u in Icc 0 B.T, B.fluct u x^2) (product B.seedLaw n) := by
  have hi := B.fluct_spaceTime hn
  unfold spaceTime at hi
  exact hi.integral_prod_right

lemma budget_int (hn : 0 < n) : Integrable B.kinBudget (product B.seedLaw n) :=
  (B.disp_square n).add (B.fluct_total hn)

theorem budget_mean (hn : 0 < n) :
    (∫ x, B.kinBudget x ∂product B.seedLaw n) ≤ B.kinCost/n := by
  unfold kinBudget
  have h₁ : (∫ x, B.displacement 0 x^2 ∂product B.seedLaw n) ≤ B.speedC^2/n := by
    unfold displacement
    rw [← B.half_mean]
    exact moment hn (B.half_meas 0) (B.half_bound B.start_time)
  rw [integral_add (B.disp_square n) (B.fluct_total hn),kinCost,add_div]
  apply add_le_add h₁
  rw [← integral_integral_swap (B.fluct_spaceTime hn)]
  have hh := integral_mono_of_nonneg (μ:=volume.restrict (Icc 0 B.T))
    (ae_of_all _ (fun u => integral_nonneg (μ:=product B.seedLaw n)
      (f:=fun x => B.fluct u x^2) (fun _ => sq_nonneg _))) (integrable_const (B.powerC^2/n))
    ((ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=B.T))).mono
      (fun _ hu => B.fluct_moment hn hu))
  apply hh.trans
  rw [setIntegral_const,Real.volume_real_Icc_of_le B.hT.le,sub_zero,smul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) B.hT_le_one

theorem kinGood_tail (hn : 0 < n) (hp : 0 < η) :
    (product B.seedLaw n).real (B.kinGood n η)ᶜ ≤ B.kinCost/n/η^2 := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => B.kinBudget_nn x))
    (B.budget_int hn) (η^2)
  rw [le_div_iff₀ (by positivity : 0 < η^2),mul_comm]
  apply le_trans _ (h.trans (B.budget_mean hn))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine measureReal_mono ?_
  intro x hx
  change ¬ B.kinBudget x ≤ η^2 at hx
  exact (lt_of_not_ge hx).le

lemma kinGood_uniform (hp : 0 < η) {x : State n} (hx : x ∈ B.kinGood n η)
    (ht : t ∈ Icc 0 B.T) : |B.displacement t x| ≤ 2*η := by
  change B.kinBudget x ≤ η^2 at hx
  have h₁ : |B.displacement 0 x| ≤ η := by
    apply le_of_sq_le_sq _ hp.le
    rw [sq_abs]
    exact (le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))).trans hx
  have h₂ := prefix_control (g:=fun u => B.fluct u x) B.hT_le_one ht hp
    (B.fluct_int_sq x) ((le_add_of_nonneg_left (sq_nonneg _)).trans hx)
  rw [← B.displacement_change ht x] at h₂
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).1],
    by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩)

end
end NewtonI.NewtonBackground
