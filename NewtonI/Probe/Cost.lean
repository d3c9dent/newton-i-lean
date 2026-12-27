import NewtonI.Probe.Exponent

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600

open Net Physical Occupation
variable {A : Cover.Family} {q : Settings} {K k N : ℕ} {R C c D W u : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {S : NewtonSample A.D.B A.n Ω}

variable {γ : ℝ}

lemma cost_identity (N K : ℕ) (q : Settings) (R W C c : ℝ) :
    (N:ℝ)*probCost N K q R W C c =
    C * (N*(K+1:ℝ)*K*(slots N:ℝ)^3*Real.exp (overhead K q W*(probeLog N)^2)) *
      Real.exp (excess K q N W + -c*N*R^2*probeH N/probeLog N) := by
  rw [probCost,risk,split_base,Real.exp_add]
  ring

lemma cost_eventual (K : ℕ) (hC : 0 < C) (hc : 0 < c) (hW : 1 ≤ W)
    (hu : γ < 1/20) (hk : 30*q.κ < γ) :
    ∀ᶠ N : ℕ in atTop, ∀ R, Listed N γ R →
      (N:ℝ)*probCost N K q R W C c ≤ Real.exp (-((N:ℝ)^γ)) := by
  have hg : 0 < γ := by linarith [q.hk]
  have hw := zero_lt_one.trans_le hW
  have hp := zero_lt_one.trans_le (pay K q.K)
  have ht : 0 ≤ overhead K q W + 1 := by unfold overhead; positivity
  obtain ⟨n,h⟩ := probe_exists_N0_exp_mul_le hg hu ht hC (half_pos hc)
  obtain ⟨n',h'⟩ := probe_exists_N0_poly_mul_exp_le (8*(K+1:ℝ)*K) (by positivity)
    61 (overhead K q W)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop n,eventually_ge_atTop n',
    extra_cost (W*price K q.K) (by positivity) hc hk] with N hn h₁ h₂ he
  intro R hr
  rw [cost_identity]
  apply le_trans _ (h N h₁ R hr.1 hr.2)
  have hbase := (mul_le_mul_of_nonneg_right (pre_factor (N:=N) (by exact_mod_cast hn) K)
    (Real.exp_pos (overhead K q W*(probeLog N)^2)).le).trans (h' N h₂)
  have hh : excess K q N W ≤ (c/2)*N*R^2*probeH N/probeLog N := he _ hr
  apply mul_le_mul (mul_le_mul_of_nonneg_left hbase hC.le) _ (Real.exp_pos _).le
    (mul_nonneg hC.le (Real.exp_pos _).le)
  rw [Real.exp_le_exp]
  simp only [div_eq_mul_inv,probeLog] at hh ⊢
  linarith only [hh]

lemma split_risk {m : ℕ} (hn : 0 < (N:ℝ)) (hm : m ≤ N) {R : Fin m → ℝ}
    (h : ∀ i, (N:ℝ)*probCost N K q (R i) W C c ≤ Real.exp (-((N:ℝ)^γ))) :
    ∑ i, probCost N K q (R i) W C c ≤ Real.exp (-((N:ℝ)^γ)) := by
  apply le_of_mul_le_mul_left _ hn
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Real.exp_pos _).le


end
end NewtonI.Probe
