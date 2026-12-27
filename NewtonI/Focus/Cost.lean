import NewtonI.Focus.Surcharge
import NewtonI.Outreach.Boost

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

def penalty (c : ℝ) (e : Edge A.n) :=
  if R.N^(-R.q.c) ≤ R.G.Q e then max 0 (Real.log (R.G.θ e/c)) else 0

def aggregate (c d : ℝ) := ∑ e, R.penalty c e ≤ d*Real.log R.N

lemma penalty_nn (c : ℝ) (e : Edge A.n) : 0 ≤ R.penalty c e := by
  unfold penalty
  split
  · exact le_max_left _ _
  exact le_rfl

lemma angle_price (hc : 2 ≤ c) (h : R.N^(-R.q.c) ≤ R.G.Q e) :
    R.G.θ e ≤ c * Real.exp (R.penalty c e) := by
  have hp : 0 < c := by linarith
  rw [mul_comm,← div_le_iff₀ hp,penalty,ite_eq_left h]
  exact (Real.log_le_iff_le_exp (div_pos (R.G.θ_pos e) hp)).mp (le_max_right _ _)

lemma plus_large (s : R.Stopped) (e : Edge A.n) : R.plus e ≤ 2*R.N^R.q.df := by
  have hi := Real.one_le_rpow R.one R.q.hf.le
  rw [plus]
  split
  next h => linarith [R.penetration s h]
  linarith

lemma plus_price (s : R.Stopped) (hc : 2 ≤ c) (hk : 0 ≤ k)
    (hd : 2*k*R.q.df ≤ R.q.D) (e : Edge A.n) :
    (R.plus e)^k / Real.sqrt (R.G.extra e).Λ ≤
      (1+c)^k * Real.exp (k*R.penalty c e) := by
  have hu := zero_le_one.trans (R.plus_one e)
  have hv := Real.one_le_exp_iff.mpr (R.penalty_nn c e)
  by_cases h : (R.G.Q e < R.N^(-R.q.c)) ∧ R.deep e
  · have hz : R.N^R.q.D ≤ (R.G.extra e).Λ := by rw [R.slow_boost s h.2 h.1]; linarith
    refine (slow R.one hk hd hu (R.plus_large s e) hz).trans ?_
    exact (Real.rpow_le_rpow (by norm_num) (show 2 ≤ 1+c by linarith) hk).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _)
        (Real.one_le_exp_iff.mpr (mul_nonneg hk (R.penalty_nn c e))))
  refine fast hk hu ?_ (by linarith) (R.G.extra e).one
  rw [plus,add_mul,one_mul]
  have hp := (le_mul_of_one_le_right (show 0 ≤ c by linarith) hv)
  split
  next he =>
    by_cases hw : R.N^(-R.q.c) ≤ R.G.Q e
    · exact add_le_add hv (R.angle_price hc hw)
    have ho : R.G.θ e < 1 := lt_of_not_ge fun hh => h ⟨lt_of_not_ge hw,he,hh⟩
    linarith
  linarith

def depthBill (c k : ℝ) (l : PairId A.n) :=
  Real.exp (k*(R.penalty c (R.label l)+S.penalty c (S.label l)))
lemma depth_one (hc : 0 ≤ k) (c : ℝ) (l : PairId A.n) : 1 ≤ R.depthBill S c k l :=
  Real.one_le_exp_iff.mpr (mul_nonneg hc (add_nonneg (R.penalty_nn _ _) (S.penalty_nn _ _)))

end
end NewtonI.Physical.Trial
