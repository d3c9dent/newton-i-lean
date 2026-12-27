import NewtonI.Coordinates.Expense

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

variable {bg : Background} {err : ℝ} {i : ℕ}
open PinMoment

def capError (bg : Background) (err : ℝ) :=
  min err (d2 bg / (100 * ((loadExponent (centrePow bg):ℝ) + 1)))

lemma capError_pos (bg : Background) (he : 0 < err) : 0 < capError bg err :=
  lt_min he (div_pos (d2_pos bg) (by positivity))

def Tight (bg : Background) (err : ℝ) :=
  0 < err ∧ eps bg err * (100 * ((loadExponent (centrePow bg):ℝ) + 1)) ≤ d2 bg

lemma tune (bg : Background) (he : 0 < err) : Tight bg (pinErr bg (capError bg err)) := by
  have h := capError_pos bg he
  refine ⟨pinErr_pos bg h,?_⟩
  rw [← le_div_iff₀ (by positivity)]
  exact ((eps_err bg (pinErr_pos bg h)).le.trans (pinErr_le bg _)).trans (min_le_right _ _)

lemma Tight.small (h : Tight bg err) : 100*eps bg err ≤ d2 bg := by
  have t := mul_nonneg (eps_pos bg h.1).le (Nat.cast_nonneg (α:=ℝ) (loadExponent (centrePow bg)))
  linarith only [h.2,t]

lemma Tight.reserve (h : Tight bg err) : 2*eps bg err ≤ pinLevels bg ((Gcut bg)+1) := by
  linarith only [h.small, d2_pos bg, pin_d2_small bg (i:=(Gcut bg)+1) le_rfl]

lemma Tight.chi (h : Tight bg err) (hi : i ≤ (Gcut bg) + 1) :
    6 * eps bg err ≤ (pinParam bg i).chi/1000 := by
  linarith only [h.small, d2_pos bg, (pin_chi_bounds bg hi).1]

lemma Tight.price (h : Tight bg err) (hi : i ≤ (Gcut bg) + 1) :
    kappa bg err * (loadExponent (centrePow bg):ℝ) ≤ (pinParam bg i).chi/5000 := by
  have hj : 1 ≤ (Trial.jointPower bg.p:ℝ) := by
    have j : 0 < Trial.jointPower bg.p := by exact_mod_cast jointPower_pos bg
    exact_mod_cast j
  have kk := (le_mul_of_one_le_right (kappa_pos bg h.1).le hj).trans (kappa_joint bg h.1).le
  have t := mul_le_mul_of_nonneg_right kk (Nat.cast_nonneg (α:=ℝ) (loadExponent (centrePow bg)))
  linarith only [h.2,t,eps_pos bg h.1,d2_pos bg,(pin_chi_bounds bg hi).1]

lemma Tight.loaded (h : Tight bg err)
    (q : P.q = qChoice bg err h.1) (hi : i ≤ (Gcut bg) + 1) :
    loadPrice bg A.b ≤ P.N^((pinParam bg i).chi/5000) := by
  have f : A.b = P.N^kappa bg err := by rw [P.scale,q]; rfl
  rw [loadPrice,f,← Real.rpow_mul_natCast P.nn.le]
  exact Real.rpow_le_rpow_of_exponent_le P.one (h.price hi)

lemma chi_alpha (bg : Background) (i : ℕ) : (pinParam bg i).chi ≤ alpha bg / 1000 := by
  have u : pinLevels bg i ≤ alpha bg / 20000 :=
    ((pinLevels_strictAnti bg).antitone (Nat.zero_le _)).trans (min_le_right _ _)
  change pinLevels bg i / 1000 ≤ _
  linarith only [u,alpha_pos bg]

lemma chi_pos (bg : Background) (i : ℕ) : 0 < (pinParam bg i).chi :=
  div_pos (pinLevels_pos bg _) (by norm_num)

def Enough (bg : Background) (err c N : ℝ) :=
  2 ≤ N^eps bg err ∧
    (∀ i ≤ (Gcut bg) + 1, FeeWindow bg (100*c) (pinParam bg i).chi N) ∧
    ∀ i (hi : i ≤ (Gcut bg)),
      Bands (coordList bg hi) (pinParam bg i) 2 ((testParams bg).chi/5) (limit bg) N (gate bg)

lemma enough (bg : Background) (he : 0 < err) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Enough bg err c n := by
  apply tendsto_natCast_atTop_atTop.eventually
  have f : ∀ᶠ N : ℝ in atTop, ∀ i ≤ (Gcut bg)+1, FeeWindow bg (100*c) (pinParam bg i).chi N :=
    (Filter.eventually_all_finite (Set.finite_Iic _)).mpr fun i _ =>
      fee_window bg (by positivity) (chi_pos bg i)
  have w : ∀ᶠ N : ℝ in atTop, ∀ i (hi : i ≤ (Gcut bg)),
      Bands (coordList bg hi) (pinParam bg i) 2 ((testParams bg).chi/5) (limit bg) N (gate bg) := by
    let X (N : ℝ) (i : Fin ((Gcut bg)+1)) :=
      Bands (coordList bg (Nat.le_of_lt_succ i.isLt)) (pinParam bg i) 2 ((testParams bg).chi/5) (limit bg) N (gate bg)
    have v : ∀ᶠ N in atTop, ∀ i, X N i := by
      apply eventually_all.mpr
      intro i
      have hi := Nat.le_of_lt_succ i.isLt
      exact bands (coordList bg hi) (by unfold stages Pins.Powers.count; omega) rfl
        (div_le_div_of_nonneg_right (pin_chi_bounds bg (i:=i) (by omega)).2 (by norm_num))
        (by norm_num) (toll_pos (stages bg)) (by unfold limit; positivity)
    filter_upwards [v] with N a i hi
    exact a ⟨i,Nat.lt_succ_of_le hi⟩
  filter_upwards [f,w,(tendsto_rpow_atTop (eps_pos bg he)).eventually (eventually_ge_atTop 2)]
    with N a b z
  exact ⟨z,a,b⟩

end
end NewtonI.Coordinates

