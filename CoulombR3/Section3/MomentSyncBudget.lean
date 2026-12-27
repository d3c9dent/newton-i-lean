import CoulombR3.Section3.MomentHeight
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}


def growth (K d N : ℝ) := (1+2*K)*Real.log N^2*N^d

def delay (p : LocalTestParams) (K d a N : ℝ) :=
  growth K d N * N^(-2*a) + 2 * N^(-(3/100:ℝ)+4*p.sigma)

def perPin (p : LocalTestParams) (K A d a N : ℝ) :=
  threshold p N + A*Real.log N * delay p K d a N

structure SyncBudget (p : LocalTestParams) (u : Calibration) (k : ℕ) (K A d a v N : ℝ) : Prop where
  amax : a < 1/10
  vmax : v < 1/3
  paired : K*Real.log N^2*N^(-a) < u.Θ⁻¹*N^(-3*v)
  total : 4*(k:ℝ)*perPin p K A d a N ≤ N^(-3*a/2)

lemma perPin_nn (p : LocalTestParams) {K N a d : ℝ} (hk : 0 < K) (ha : 0 < A) (h : 3 ≤ N) :
    0 ≤ perPin p K A d a N := by
  unfold perPin threshold delay growth
  positivity [log_pos_of_three_le h,show 0 < N by linarith]

theorem sync_budget (u : Calibration) (p : LocalTestParams) {K a v : ℝ} (k : ℕ)
    (hk : 0 < K) (ha : 0 < A) (hv : 0 < v) (hd : d < v)
    (lo : 100000 * v < a) (hi : a < p.chi/10000) :
    ∀ᶠ N : ℝ in atTop, SyncBudget p u k K A d a v N := by
  have c := p.chi_le_ten_neg4
  have hl := p.hlam_lt
  norm_num at hl c
  have hs : p.sigma = p.lam/100 := rfl
  have ht := u.ht
  filter_upwards [eventually_ge_atTop (3:ℝ),
    log_budget (show -a < -3*v by linarith) (show 0 ≤ 2*u.Θ*K by positivity) 2,
    power (show -p.chi/2 < -3*a/2 by linarith) (show 0 ≤ 3*(k:ℝ) by positivity),
    log_budget (show d + -2*a < -3*a/2 by linarith)
      (show 0 ≤ 12*(k:ℝ)*A*(1+2*K) by positivity) 3,
    log_budget (show -(3/100:ℝ)+4*p.sigma < -3*a/2 by linarith)
      (show 0 ≤ 24*(k:ℝ)*A by positivity) 1] with N hn lower small heavy recent
  have np : 0 < N := by linarith
  refine ⟨by linarith,by linarith,?_,?_⟩
  · rw [lt_inv_mul_iff₀ ht]
    linarith only [lower,Real.rpow_pos_of_pos np (-3*v)]
  unfold perPin delay growth threshold
  rw [Real.rpow_add np] at heavy
  rw [pow_one] at recent
  linarith only [small,heavy,recent]

lemma stage_gaps {J : ℕ} (L : CoordPowers J) (j : Fin J) :
    100000 * L.ν' < L.a j ∧ L.a j < (L.ν/1000) / 10000 := by
  constructor
  · have tg : 0 ≤ (L.G:ℝ)*(L.ε+L.ν') := by positivity [L.hν_pos,L.hε_pos]
    linarith [L.eps_nu_lt_a_div j,L.hε_pos]
  exact (L.ha_le_b j).trans (L.b_lt_chi_div j)

end
end CoulombR3.Section3.PinMoment
