import NewtonI.Focus.Factor

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Focus
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R S : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {k c d Z : ℝ} {l : PairId A.n}

lemma plus_cost (s : R.Stopped) (hk : 0 ≤ k)
    (hd : 2*(k+1)*R.q.df ≤ R.q.D) (e : Edge A.n) :
    (R.plus e)^k ≤ 2^k * Real.sqrt A.b := by
  have hn := zero_le_one.trans (R.plus_one e)
  have h₁ : 2*k*R.q.df ≤ R.q.κ := by linarith [R.q.hf,R.q.deep]
  have h₂ : (R.N^R.q.df)^k ≤ Real.sqrt A.b := by
    rw [R.scale]
    exact scaled_power R.one h₁
  refine (Real.rpow_le_rpow hn (R.plus_large s e) hk).trans ?_
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg R.nn.le _)]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

abbrev coarse (A : Cover.Family) (k : ℝ) := k*base k*((2:ℝ)^Focus.power k)^2*A.b
abbrev mixFactor (k : ℝ) := coarse A k * (A.b^102*R.K^2)

lemma coarse_nn (A : Cover.Family) (hk : 0 ≤ k) : 0 ≤ coarse A k := by
  have := A.bp
  have := base_pos k
  unfold coarse
  positivity

lemma mixFactor_nn (hk : 0 ≤ k) : 0 ≤ R.mixFactor k :=
  mul_nonneg (coarse_nn A hk) (mul_nonneg (pow_nonneg A.bp.le _) (sq_nonneg _))

lemma WordData.crude {R S : Trial A} (w : R.WordData S k c d) (l : PairId A.n) :
    R.unitFee S k c l ≤ coarse A k := by
  have hk := w.step
  have he := base_pos k
  have hp : 0 ≤ Focus.power k := by linarith [power_ge hk]
  have hu := zero_le_one.trans (R.plus_one (R.label l))
  have hv := zero_le_one.trans (S.plus_one (S.label l))
  have hh := mul_le_mul (R.plus_cost w.left hp w.scale₁ (R.label l))
    (S.plus_cost w.right hp w.scale₂ (S.label l)) (Real.rpow_nonneg hv _) (by positivity)
  rw [← Real.mul_rpow hu hv,mul_mul_mul_comm,← sq,← sq,Real.sq_sqrt A.bp.le] at hh
  rw [unitFee]
  apply (div_le_self (mul_nonneg (mul_nonneg hk he.le)
    (Real.rpow_nonneg (zero_le_one.trans (R.pairPlus_one S l)) _))
    (R.depth_one S (by linarith) c l)).trans
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg hk he.le)).trans_eq
    (mul_assoc _ _ _).symm

end
end NewtonI.Physical.Trial
