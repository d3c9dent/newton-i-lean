import NewtonI.Sync.Lags

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Timing
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix
open scoped Classical Sym2
set_option maxRecDepth 3800
variable {A : Cover.Family} {q : Settings} {n : ℕ} {t u p d U C D K N L r b s : ℝ}

open Local
def validCost (q : Settings) (N : ℕ) (p : ℕ) (a : ℝ) :=
  let K := Edges.common (q.C p N)
  K*(N:ℝ)^(-2*a) ≤ 1/4 ∧ (2*K*K+1)*(N:ℝ)^(-2*a) < 1/2

lemma price_eventual {p : ℕ} {a : ℝ} (ha : 0 < a)
    (h : 13*(q.κ*(Settings.power p:ℝ)) < a/2) : ∀ᶠ n in atTop, validCost q n p a := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Edges.size_exponent h),
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 8),eventually_ge_atTop 1] with n hc hn hz
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hz
  have hp := zero_lt_one.trans_le h₁
  let K := Edges.common (q.C p n)
  have hk : 1 ≤ K := by
    apply le_trans _ (Edges.common_large _)
    all_goals exact one_le_pow₀ (Real.one_le_rpow h₁ q.hk.le)
  have h₀ : K ≤ (n:ℝ)^(a/2) := by unfold K;rw [q.C_eq];exact hc
  have h₂ : K*K ≤ (n:ℝ)^a :=
    (mul_le_mul h₀ h₀ (zero_le_one.trans hk) (Real.rpow_pos_of_pos hp _).le).trans_eq
      (by rw [← Real.rpow_add hp,add_halves])
  change 8 ≤ (n:ℝ)^a at hn
  change K*(n:ℝ)^(-2*a) ≤ 1/4 ∧ (2*K*K+1)*(n:ℝ)^(-2*a) < 1/2
  rw [neg_mul,Real.rpow_neg hp.le,two_mul,Real.rpow_add hp,← div_eq_mul_inv,← div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith only [h₂,hn,mul_le_mul_of_nonneg_right hn (Real.rpow_pos_of_pos hp a).le,
    le_mul_of_one_le_right (zero_le_one.trans hk) hk]

end
end NewtonI.Timing
