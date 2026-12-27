import NewtonI.Net.Radius
import NewtonI.Secant.Rough

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ}

lemma weak_smallness (s : R.Stopped) (hi : ¬R.G.isolated R.L e)
    (a : 8*(Net.factor k)^2 ≤ A.b) :
    8*(Net.factor k)^2 * R.N * R.Umin^2 * (R.G.path e).I ≤ 1 := by
  have hw := le_of_not_ge fun hw => hi ((R.proposition_local s).large e hw)
  have he : (R.G.path e).I ≤ R.N^(-(1/2:ℝ)+2*R.L.lam) := R.light_impulse s hw
  have h := (show 8*(Net.factor k)^2 ≤ R.N^R.L.lam from
    a.trans ((le_self_pow₀ A.b1 (show 1 ≠ (0:ℕ) by decide)).trans (R.b_lam (by decide))))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h R.nn.le) (sq_nonneg R.Umin))
    he (R.G.path e).I_nn (by have := R.nn; positivity)).trans ?_
  change R.N^R.L.lam * R.N * (R.N^(-(1:ℝ)/3) * R.N^(10*R.L.lam))^2 *
    R.N^(-(1/2:ℝ)+2*R.L.lam) ≤ 1
  rw [← Real.rpow_add_one R.nn.ne',← Real.rpow_add R.nn,← Real.rpow_mul_natCast R.nn.le,
    ← Real.rpow_add R.nn,← Real.rpow_add R.nn]
  apply Real.rpow_le_one_of_one_le_of_nonpos R.one
  have h₁ := R.L.hlam_lt
  norm_num at h₁
  push_cast
  linarith

lemma weak_volume (s : R.Stopped) (hi : ¬R.G.isolated R.L e)
    (a : 8*(Net.factor k)^2 ≤ A.b) (hp : 0 < p) (hu : 0 < U)
    (h : p*U ≤ (Net.factor k)^2*R.Umin^2) :
    volume (R.P.J ∩ {v | R.P.r e.l e.r v ≤ 2*p}) ≤ ENNReal.ofReal (p/(2*U)) := by
  have hn := R.nn
  have h₀ := R.weak_smallness s hi a
  apply ((R.G.path e).volume_bound inter_subset_left (show 0 ≤ R.N*(2*p)^2 by positivity)
    (fun _ ht => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((R.G.path e).rad _ ht.1).le ht.2 2) hn.le)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity)]
  have hv := mul_le_mul_of_nonneg_right h (mul_nonneg hn.le (R.G.path e).I_nn)
  linarith only [mul_le_mul_of_nonneg_left hv hp.le,mul_le_mul_of_nonneg_left h₀ hp.le]

lemma weak_windows (s : R.Stopped) (l : R.light) (hi : ¬R.G.isolated R.L e)
    (hk : 0 < k) (a : 8*(Net.factor k)^2 ≤ A.b) (hd : 0 < d) (hd' : d ≤ 1) :
    CoveredByIntervals (R.P.J ∩ {v | R.P.r e.l e.r v ≤ Net.radius k R.N d})
      (4*R.q.K+1) ((48+2*C₂ R.q.K)*d) := by
  let p := Net.radius k R.N d
  let U := Net.speed p d R.Umin
  have hp : 0 < p := Net.radius_pos hk R.nn hd
  have he : p^3 = Net.factor k*d^2/R.N := Net.cube hk R.nn hd
  have hb : Pair.scale A.n ≤ R.Umin := le_mul_of_one_le_right (scale_pos R.P.size).le
    (Real.one_le_rpow R.one (by linarith [R.L.hlam_pos]))
  have h₁ : R.Umin ≤ U := le_max_right _ _
  have hu := R.U_pos.trans_le h₁
  have h₀ : p*U ≤ (Net.factor k)^2*R.Umin^2 := Net.speed_le (Net.factor_one hk)
    hd hd' (scale_pos R.P.size) hp hb (by rw [scale_cube,he,div_eq_mul_inv]; rfl)
  have hv := R.weak_volume s hi a hp hu h₀
  have hr : p/U ≤ d := by
    rw [div_le_iff₀ hu,mul_comm]
    exact (div_le_iff₀ hd).mp (le_max_left _ _)
  let X := particle R s l e.l
  let Y := particle R s l e.r
  have hd' : X.dom Y = R.P.J := by change Icc 0 (min R.P.s R.P.s) = _; rw [min_self]
  rw [← hd'] at hv ⊢
  exact Curve.window_cover (X:=X) (Y:=Y) R.nn h₁ hp hv hd hr
    (Net.speed_window _ (Net.factor_one hk) hd R.nn hp he R.Umin)

end
end NewtonI.Physical.Trial
