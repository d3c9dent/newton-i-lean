import NewtonI.Bulk.Size

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

open Bulk

structure Control (G : ℝ) : Prop where
  s : R.Stopped
  trace : R.traceSize
  tree : R.trees R.q.β
  arms : R.arms G
  cost : 0 ≤ G
  size : Bulk.Size R.q A.D.B.L0 G A.n

abbrev start := Bulk.base R.q A.n
lemma start_pos : 0 < R.start := Real.rpow_pos_of_pos R.P.nn _
lemma start_le (h : 0 ≤ t) : R.start ≤ R.rho t := by
  exact le_mul_of_one_le_right R.start_pos.le (Real.one_le_exp (div_nonneg h R.step_pos.le))
lemma gr_ge : 1 ≤ R.gr := gr_one A.D.B.hL0

variable (a : R.Control G)
include a

lemma log_one : 1 ≤ R.logN := le_trans (by norm_num : (1:ℝ) ≤ 2) a.size.log
lemma step_one : R.step ≤ 1 := h_le (R.log_one a)
lemma root_step : Real.sqrt R.step ≤ 1 := Real.sqrt_le_one.mpr (R.step_one a)
lemma step_root : R.step ≤ Real.sqrt R.step := by
  rw [Real.le_sqrt R.step_pos.le R.step_pos.le]
  exact sq_le R.step_pos.le (R.step_one a)
lemma step_cost : 1 ≤ R.logN * Real.sqrt R.step := log_root (R.log_one a)
lemma arm_rows : R.Rows G := R.rows a.size.log a.cost a.arms a.tree

lemma start_budget : 2 * R.gr * R.smallCharge ≤ R.start := by
  rw [smallCharge,R.scale,← mul_assoc]
  exact a.size.small
lemma small_budget : 2*R.smallCharge ≤ R.start :=
  le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (by norm_num : (0:ℝ) ≤ 2) R.gr_ge) R.smallCharge_nn) (R.start_budget a)

lemma displacement (i : Fin A.n) (ht : t ∈ R.P.J) (hr : R.rho t ≤ r) :
    R.shift i t ≤ r + R.largeShift i := by
  apply (R.shift_bound a.s i ht).trans
  have hx : 2*R.gr*R.coef*R.step ≤ 1 := a.size.shift
  have h₁ := (mul_le_mul_of_nonneg_right hx (R.rho_pos t).le)
  have h₂ := (R.start_budget a).trans (R.start_le ht.1)
  unfold env drive largeShift
  linarith only [h₁,h₂,hr]

lemma component_probe (i : Fin A.n) (ht : t ∈ R.P.J) (hr : R.rho t ≤ r) :
    Probe.Class R.q r t (R.full (R.block R.q.β i)) := by
  refine ⟨rfl,a.s,a.trace,ht,?_⟩
  intro j u hu
  have h : R.rho u ≤ r := (bulkRho_le_of_le R.two hu.2).trans hr
  have hb := R.block_size a.tree R.q.bp i
  let X := R.full (R.block R.q.β i)
  apply (X.prebulk a.s (R.full_sealed (R.closed_block _ _)) le_rfl j
    (Icc_subset_Icc_right ht.2 hu)).trans
  have hc : (((R.block R.q.β i).card:ℝ) + R.q.K) * charge A.n A.b R.F ≤ r := by
    apply le_trans _ (((R.small_budget a).trans (R.start_le hu.1)).trans h)
    rw [smallCharge,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (charge_nn A _)
    rw [two_mul]
    exact add_le_add (Nat.cast_le.mpr hb) le_rfl
  change R.coef*R.rho u + _ ≤ _
  apply (add_le_add (mul_le_mul_of_nonneg_left h R.coef_nn) hc).trans
  rw [← add_one_mul,Probe.slope,mul_comm r]
  exact mul_le_mul_of_nonneg_right a.size.slope ((R.rho_pos u).le.trans h)


end
end NewtonI.Physical.Trial
