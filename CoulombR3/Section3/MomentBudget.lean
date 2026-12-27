import CoulombR3.Section3.MomentRecent
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}


theorem log_budget {a b K : ℝ} (h : a < b) (hk : 0 ≤ K) (m : ℕ) :
    ∀ᶠ N : ℝ in atTop, K*Real.log N^m * N^a ≤ N^b := by
  have hp : 0 < 1 + K := by linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop (m:ℝ) (sub_pos.mpr h)).bound (inv_pos.mpr hp)] with N hn s
  have np : 0 < N := by linarith
  have l := Real.log_pos hn
  simp only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_pos (pow_pos l _),
    abs_of_pos (Real.rpow_pos_of_pos np _)] at s
  have k : K*Real.log N^m ≤ N^(b-a) :=
    (mul_le_mul_of_nonneg_right (show K ≤ 1+K by linarith) (pow_nonneg l.le _)).trans
      ((le_inv_mul_iff₀ hp).mp s)
  refine (mul_le_mul_of_nonneg_right k (Real.rpow_nonneg np.le a)).trans_eq ?_
  rw [← Real.rpow_add np,sub_add_cancel]

def hν (p : LocalTestParams) (N : ℝ) := N^(-p.nu)
def threshold (p : LocalTestParams) (N : ℝ) := N^(-p.chi/2)/4
def constant (u : Calibration) (M : ℝ) := (u.c^3)⁻¹*(1+M)*u.Θ

structure Budget (p : LocalTestParams) (u : Calibration) (A d M N : ℝ) : Prop where
  enough : M ≤ N^d
  small : A*Real.log N*N^(-1/10:ℝ) ≤ threshold p N
  weak : N^(-p.a/2) ≤ threshold p N
  late : recentBudget N A p.sigma ≤ threshold p N
  peak : (u.c^3)⁻¹*(1+N^d)*N^(-p.chi) ≤ threshold p N
  near : M*N^(-3*p.nu+p.chi) ≤ hν p N / 16
  tail : 16*(u.c^3)⁻¹*u.Θ*N^(-3*p.nu+p.chi)/(hν p N/16) ≤ hν p N/4

theorem budget (u : Calibration) {A d M : ℝ} (ha : 0 < A) (hm : 1 ≤ M)
    (hd : 0 < d) (p : LocalTestParams) (hp : d < p.nu/100000) :
    ∀ᶠ N : ℝ in atTop, Budget p u A d M N := by
  have l := p.hlam_lt
  have w := p.hnu_lt
  have a := p.a_eq
  have chi : p.chi = p.nu/1000 := rfl
  have sg : p.sigma = p.lam/100 := rfl
  norm_num at l
  have cp := u.hc
  have tp := u.ht
  have mp : 0 < M := by linarith
  filter_upwards [eventually_ge_atTop (3:ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop M),
    log_budget (show (-1/10:ℝ) < -p.chi/2 by linarith) (show 0 ≤ 4*A by positivity) 1,
    power (show -p.a/2 < -p.chi/2 by linarith) (by norm_num : (0:ℝ) ≤ 4),
    log_budget (show -(3/100:ℝ)+4*p.sigma < -p.chi/2 by linarith) (show 0 ≤ 16*A by positivity) 1,
    log_budget (show -(1/1000:ℝ) < -p.chi/2 by linarith) (show 0 ≤ 8*A by positivity) 1,
    power (show d+ -p.chi < -p.chi/2 by linarith) (show 0 ≤ 8*(u.c^3)⁻¹ by positivity),
    power (show -3*p.nu+p.chi < -p.nu by linarith) (show 0 ≤ 16*M by positivity),
    power (show -3*p.nu+p.chi < -p.nu+ -p.nu by linarith)
      (show 0 ≤ 1024*(u.c^3)⁻¹*u.Θ by positivity)] with N hn big lo weak recent o off near tail
  have np : 0 < N := by linarith
  simp only [pow_one,Real.rpow_add np] at recent lo o off tail
  refine ⟨big,?_,?_,?_,?_,?_,?_⟩
  · unfold threshold; linarith
  · unfold threshold; linarith
  · unfold recentBudget threshold; linarith
  · unfold threshold
    have b := mul_le_mul_of_nonneg_right (show 1+N^d ≤ 2*N^d by linarith)
      (show 0 ≤ (u.c^3)⁻¹*N^(-p.chi) by positivity)
    linarith
  · unfold hν; linarith
  unfold hν
  rw [div_le_iff₀ (by positivity),Real.rpow_add np]
  linarith

end
end CoulombR3.Section3.PinMoment
