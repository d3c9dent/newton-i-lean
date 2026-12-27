import NewtonI.Fan.Present

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net Fan
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

def mildCost (L : ℝ) := 1+(1+L)*gron L

lemma charge_mono (h : p ≤ U) : charge R.N A.b p ≤ charge R.N A.b U := by
  rw [Costs.split R.nn R.log_pos.le,Costs.split R.nn R.log_pos.le A.b U]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (charge_nn A _)

lemma beta_inequalities : R.q.β ≤ beta0 ∧ R.L.rho/12+beta0/2 ≤ 2*gamma0 := by
  have h := R.q.β_le
  rw [LocalTestParams.a_eq] at h
  have hl := R.q.test.hlam_lt
  norm_num at hl
  unfold L LocalTestParams.rho LocalTestParams.sigma beta0 gamma0
  constructor <;> linarith

lemma mild_drive (hm : mild R.w i) : R.M + R.drive i ≤ fanInner R.N := by
  have hw := hm (R.kmax i) (R.k_ne i)
  have hp : R.F ≤ R.N^beta0 := Real.rpow_le_rpow_of_exponent_le R.one R.beta_inequalities.1
  have h₁ : R.smallCharge ≤ (R.q.K:ℝ)*charge R.N A.b (R.N^beta0) :=
    mul_le_mul_of_nonneg_left (R.charge_mono hp) (Nat.cast_nonneg _)
  have h₂ : R.rare i ≤ (R.q.K:ℝ)*charge R.N A.b (R.N^beta0) := by
    unfold rare
    split
    · exact mul_le_mul_of_nonneg_left (R.charge_mono hw) (Nat.cast_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (charge_nn A _)
  apply le_trans _ ((R.cost.power bpos.le).trans (Real.rpow_le_rpow_of_exponent_le R.one
    (show -(1/2:ℝ)+R.L.rho/12+beta0/2 ≤ -(1/2:ℝ)+2*gamma0 by linarith [R.beta_inequalities.2])))
  unfold drive loss
  have h₃ : 0 ≤ charge R.N A.b (R.N^beta0) := charge_nn A _
  linarith only [h₁,h₂,R.cost.nn,h₃]

lemma mild_shift (s : R.Stopped) (hm : mild R.w i) (ht : t ∈ R.P.J) :
    R.shift i t ≤ R.gr*fanInner R.N := by
  have h : R.step ≤ 1 := Bulk.h_le (one_lt_log_of_three_le R.P.sample).le
  apply (R.shift_bound s i ht).trans
  apply mul_le_mul_of_nonneg_left _ R.gr_pos.le
  apply le_trans _ (R.mild_drive hm)
  exact add_le_add ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right R.coef_nn h)
    (R.rho_pos _).le).trans (allowance_mono R.P.sample R.q.cost.le R.q.γ (R.P.full ht).2)) le_rfl

lemma mild_phase (s : R.Stopped) (hm : mild R.w i) (ht : t ∈ R.P.J) :
    ‖R.P.z t i - A.D.B.Φ t (R.P.x i)‖ ≤ mildCost A.D.B.L0 * fanInner R.N := by
  have he := A.D.B.hL0
  have hb := fanInner_pos R.nn
  have h₁ : R.accum i t ≤ R.gr*fanInner R.N := by
    refine le_trans (intervalIntegral.integral_mono_on ht.1
      (((R.cshift i).mono (R.sub_I ht)).intervalIntegrable)
      (intervalIntegrable_const (c:=R.gr*fanInner R.N))
      (fun _ h => R.mild_shift s hm (Icc_subset_Icc_right ht.2 h))) ?_
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact mul_le_of_le_one_left (mul_pos R.gr_pos hb).le (R.time_one ht)
  have h₂ : R.coef*R.rho t ≤ R.M :=
    allowance_mono R.P.sample R.q.cost.le R.q.γ (R.P.full ht).2
  have h₃ := (R.drift_le s i ht).trans (add_le_add ((add_le_add h₂ le_rfl).trans (R.mild_drive hm))
    (mul_le_mul_of_nonneg_left h₁ he))
  change max (R.shift i t) (R.vs i t) ≤ _
  rw [mildCost]
  change _ ≤ (1+(1+A.D.B.L0)*R.gr)*fanInner R.N
  have h₄ := mul_pos R.gr_pos hb
  apply _root_.max_le
  · apply (R.mild_shift s hm ht).trans
    linarith only [hb,mul_nonneg he h₄.le]
  · apply h₃.trans
    linarith only [h₄]

end
end NewtonI.Physical.Trial
