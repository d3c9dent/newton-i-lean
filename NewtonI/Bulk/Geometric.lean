import NewtonI.Bulk.Local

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
def series := (1-Real.exp (-1))⁻¹
lemma series_pos : 0 < series := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
def Large (K : ℕ) (H M G C D C₁ : ℝ) := 2 < C₁ ∧ 4*shortCost K H M G C D*series ≤ C₁
lemma large_eventual (K : ℕ) (H M G C D : ℝ) :
    ∀ᶠ C₁ in atTop, Large K H M G C D C₁ :=
  (eventually_gt_atTop 2).and (eventually_ge_atTop _)

structure Tested (G C D : ℝ) : Prop extends R.Control G where
  c : 0 ≤ C
  d : 0 ≤ D
  tests : R.Windows C D
  large : Large R.q.K A.H A.M G C D R.q.C₁

variable {B : Finset (Fin A.n)} (x : R.Tested G C D)
include x

theorem half_remainder (h : R.omitSet i B) (ht : t ∈ R.P.J) :
    ‖R.remainder i B t‖ ≤ allowance A.n R.q.γ R.q.C₁ t / 2 := by
  have hn := R.budget_nn G x.c x.d
  have hl := R.log_pos
  have hh := R.step_pos
  have he := geometric_bootstrap (f:=fun t => ‖R.remainder i B t‖) (T:=R.P.s)
    R.step_pos R.start_pos.le
    (show 0 ≤ 2*R.budget G C D*R.logN*Real.sqrt R.step by positivity)
    (by rw [R.remainder_zero,norm_zero]) (by
      intro u t hu hut ht hlen
      obtain ⟨r,hx⟩ := R.slice x.toControl x.c x.d x.tests i ⟨hu.trans hut,ht⟩ ⟨hu,hut⟩ hlen
      exact hx.step_error h) t ht.1 ht.2
  rw [abs_of_nonneg (norm_nonneg _)] at he
  apply he.trans
  change 2*R.budget G C D*R.logN*Real.sqrt R.step*R.rho t*series ≤
    R.q.C₁*R.logN*Real.sqrt R.step*R.rho t/2
  have hk : 4*R.budget G C D*series ≤ R.q.C₁ := x.large.2
  linarith only [mul_le_mul_of_nonneg_right hk
    (mul_nonneg (mul_nonneg hl.le (Real.sqrt_nonneg R.step)) (R.rho_pos t).le)]

lemma slack (ht : t ∈ R.P.J) :
    R.smallCharge < allowance A.n R.q.γ R.q.C₁ t / 2 := by
  have hl := R.step_cost x.toControl
  have hh := R.small_budget x.toControl
  have hb := R.start_le ht.1
  have h₁ : 1 < R.q.C₁*(R.logN*Real.sqrt R.step) :=
    lt_of_lt_of_le (by linarith [x.large.1]) (le_mul_of_one_le_right R.q.cost.le hl)
  change R.smallCharge < R.q.C₁*R.logN*Real.sqrt R.step*R.rho t/2
  linarith only [hh,hb,mul_lt_mul_of_pos_right h₁ (R.rho_pos t)]


end
end NewtonI.Physical.Trial
