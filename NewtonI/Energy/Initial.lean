import NewtonI.Energy.Conservation
import NewtonI.Concentration.PairSum

/-! The initial potential: exact bias and variance at most C/N.
No exclusion of close initial pairs is made here. -/
open Set Function MeasureTheory ProbabilityTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI
open Concentration Energy Particles
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
variable {n : ℕ} {η : ℝ}

namespace Particles
theorem potential_U : (potential (n:=n)) = U invDist := by
  funext x
  rw [potential,U,Finset.sum_apply,Fintype.sum_prod_type]
  change (((n:ℝ)⁻¹ / 2) * ∑ i, ∑ j, ‖diff x i j‖⁻¹) / n =
    (∑ i, ∑ j, ‖diff x i j‖⁻¹) * (1/(2*(n:ℝ)^2))
  simp only [div_eq_mul_inv,mul_inv,← inv_pow,one_mul]; ring

lemma potential_meas (n : ℕ) : Measurable (potential (n:=n)) := by
  rw [potential_U]
  unfold U
  simp only [Finset.sum_apply]
  exact (Finset.measurable_fun_sum _ (fun a _ =>
    invDist_meas.comp (section_meas a.1 a.2))).mul_const _

lemma potential_symm (σ : Perm n) (x : State n) :
    potential (permute σ x) = potential x := by
  have he (i : Fin n) : (∑ j, ‖diff (permute σ x) i j‖⁻¹) = ∑ j, ‖diff x (σ i) j‖⁻¹ :=
    Equiv.sum_comp σ (fun j => ‖diff x (σ i) j‖⁻¹)
  unfold potential
  simp_rw [he]
  rw [Equiv.sum_comp σ (fun i => ∑ j, ‖diff x i j‖⁻¹)]
end Particles

namespace NewtonBackground
variable (B : NewtonBackground)
theorem potential_kernel : Concentration.Kernel B.seedLaw invDist B.kernelC := by
  refine ⟨invDist_meas,by simp [invDist],fun p => inv_nonneg.mpr (norm_nonneg _),?_,?_⟩
  · have h := B.invDist_int B.start_time
    rw [B.law_pair_zero] at h
    exact h
  · have h := B.invDist_bound B.start_time
    rw [B.law_pair_zero] at h
    exact h

lemma potential_L2 (n : ℕ) : MemLp potential 2 (product B.seedLaw n) := by
  rw [potential_U]
  exact B.potential_kernel.U_l2 n

theorem potential_bias (hn : 0 < n) :
    (∫ x, potential x ∂product B.seedLaw n) - B.pot 0 = -(B.pot 0)/n := by
  rw [potential_U,B.potential_kernel.U_mean hn,pot,B.law_pair_zero]
  unfold basePair
  ring

theorem potential_variance (hn : 0 < n) :
    variance potential (product B.seedLaw n) ≤ B.kernelC/n := by
  rw [potential_U]
  exact B.potential_kernel.U_variance hn

def potentialGood (n : ℕ) (η : ℝ) :=
  {x : State n | |potential x - ∫ y, potential y ∂product B.seedLaw n| ≤ η}
lemma potentialGood_meas (n : ℕ) (η : ℝ) : MeasurableSet (B.potentialGood n η) :=
  measurableSet_le ((potential_meas n).sub measurable_const).abs measurable_const
lemma potentialGood_symm (n : ℕ) (η : ℝ) : SymmetricEvent (B.potentialGood n η) := by
  intro σ x
  simp only [potentialGood,mem_ofPred_eq,potential_symm]

lemma potential_tail (hn : 0 < n) (hp : 0 < η) :
    (product B.seedLaw n).real (B.potentialGood n η)ᶜ ≤ B.kernelC/n/η^2 := by
  have h := tail (B.potential_L2 n) hp
  apply le_trans _ (h.trans (div_le_div_of_nonneg_right (B.potential_variance hn) (sq_nonneg _)))
  refine measureReal_mono ?_
  intro x hx
  change ¬ |potential x - ∫ y, potential y ∂product B.seedLaw n| ≤ η at hx
  exact (lt_of_not_ge hx).le

lemma potential_error (hn : 0 < n) (hp : 1 ≤ (n:ℝ)*η) {x : State n}
    (hx : x ∈ B.potentialGood n η) :
    |potential x - B.pot 0| ≤ (1+|B.pot 0|)*η := by
  apply (abs_sub_le _ (∫ y, potential y ∂product B.seedLaw n) _).trans
  rw [B.potential_bias hn,abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),add_mul,one_mul]
  apply add_le_add hx
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
  nlinarith only [mul_le_mul_of_nonneg_left hp (abs_nonneg (B.pot 0))]

end NewtonBackground
end
end NewtonI
