import NewtonI.Repeat.Mass

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}

open Local
variable (S : Trial A) {J : Set ℝ}

def RepeatSize (q : Settings) (n : ℕ) :=
  Repeat.Scales q.test 1 1 n ∧ 28802 ≤ q.b n

lemma repeat_eventual (q : Settings) : ∀ᶠ n : ℕ in atTop, RepeatSize q n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Repeat.scales q.test zero_lt_one zero_lt_one),q.grows 28802] with n h g
  exact ⟨h,g⟩

abbrev repeatSize := RepeatSize R.q A.n
lemma r_big (a : R.repeatSize) : 28802 ≤ A.b := R.scale.ge.trans' a.2

lemma diffuse (s : R.Stopped) (a : R.repScales) (hi : ¬R.G.isolated R.L e)
    (hu : u ≤ R.P.s) :
    Repeat.Diffuse R.N u R.ζ R.βr (R.rad e) := by
  have hh : Icc 0 u ⊆ R.P.J := Icc_subset_Icc_right hu
  have he := ((R.proposition_local s).classes e).resolve_left hi
  refine ⟨R.rep_impulse s hi hu,?_,?_⟩
  · intro B _ hb
    rcases he with h|h
    · exact (R.weak_mass a h (hb.trans hh)).trans (R.ζ_le.trans
        (one_le_inv₀ R.βr_pos |>.mpr (a.order.trans R.ζ_le)))
    · exact R.recent_mass a h (hb.trans hh)
  · exact he.imp (fun h => R.weak_mass a h hh) (fun h => R.recent_window a h hu)

lemma peak_bound (s : R.Stopped) (a : R.repeatSize) (h : R.passing e) (hu : u ≤ R.P.s) :
    Repeat.impulse R.N u (R.rad e) ≤ A.b^2*R.G.θ e*R.G.Q e := by
  apply (Repeat.impulse_restrict R.nn (R.regular e) hu).trans
  rw [R.impulse_eq]
  apply (R.incident_I s h).trans
  apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (by norm_num) (R.G.QQ e).le)).trans
  have hb : 28802 ≤ A.b^2 := (R.r_big a).trans (le_self_pow₀ A.b1 (by decide))
  linarith only [mul_le_mul_of_nonneg_right hb (mul_pos (R.G.θ_pos e) (R.G.QQ e)).le]

def peak (s : R.Stopped) (a : R.repeatSize) (h : R.passing e) (hu : u ≤ R.P.s) :
    Repeat.Peak R.N u (1/121) (A.b^2) (R.rad e) where
  p := R.G.p e
  τ := R.G.τ e
  Q := R.G.Q e
  θ := R.G.θ e
  hp := R.G.pp e
  hQ := R.G.QQ e
  floor := R.G.Q_lower e
  nonneg := (R.G.θ_pos e).le
  cap := (R.penetration s h).trans ((Real.rpow_le_rpow_of_exponent_le R.one R.q.shallow).trans
    (R.scale.ge.trans (le_self_pow₀ A.b1 (by decide))))
  radial t ht := R.on_pass s h t (Icc_subset_Icc_right hu ht)
  bound := R.peak_bound s a h hu

lemma five : A.b^5 ≤ R.N^(R.L.chi/20) := by
  have hh : (A.b^5)^20 ≤ R.K := by
    rw [← pow_mul]
    apply le_trans (pow_le_pow_right₀ A.b1 (by decide : 5*20 ≤ 200))
    apply R.large_power.trans
    simpa using Edges.common_le R.unit_C (show 5 ≤ 13 by decide) (show (1:ℝ) ≤ 288 by norm_num)
  apply (pow_le_pow_iff_left₀ (pow_pos A.bp _).le (Real.rpow_nonneg R.nn.le _)
    (show 20 ≠ (0:ℕ) by decide)).mp
  rw [← Real.rpow_mul_natCast R.nn.le,
    show R.L.chi/20*↑(20:ℕ) = R.L.chi by push_cast; ring]
  exact hh.trans R.ready.common

abbrev repeatLimit := R.N^(-R.L.chi/5)
lemma rep_budget : A.b^5*R.ζ ≤ R.repeatLimit := by
  apply (mul_le_mul_of_nonneg_right R.five R.ζ_pos.le).trans_eq
  rw [ζ,Repeat.z,← Real.rpow_add R.nn]
  unfold repeatLimit
  congr 1
  ring

lemma rep_both (a : R.repeatSize) :
    2*(2/(1/121:ℝ))*(A.b^2)^(2:ℝ)*R.ζ ≤ R.repeatLimit := by
  rw [Real.rpow_two]
  apply le_trans _ R.rep_budget
  apply mul_le_mul_of_nonneg_right _ R.ζ_pos.le
  have hb : 484 ≤ A.b := by linarith [R.r_big a]
  linarith only [mul_le_mul_of_nonneg_right hb (pow_pos A.bp 4).le]

lemma rep_single (a : R.repeatSize) :
    2/(1/121:ℝ)*(A.b^2+1)*R.ζ ≤ R.repeatLimit := by
  refine le_trans ?_ (R.rep_both a)
  rw [Real.rpow_two]
  apply mul_le_mul_of_nonneg_right _ R.ζ_pos.le
  have h : 1 ≤ A.b^2 := one_le_pow₀ A.b1
  linarith only [h,le_self_pow₀ h (show 2 ≠ (0:ℕ) by decide)]

lemma rep_none (a : R.repeatSize) : 12*2*R.ζ ≤ R.repeatLimit := by
  apply le_trans _ R.rep_budget
  exact mul_le_mul_of_nonneg_right ((by linarith [R.r_big a] : (12:ℝ)*2 ≤ A.b).trans
    (le_self_pow₀ A.b1 (by decide))) R.ζ_pos.le

end
end NewtonI.Physical.Trial
