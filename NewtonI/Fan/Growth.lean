import NewtonI.Fan.Entry

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Fan
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix Occupation Net
open scoped Classical
set_option maxRecDepth 3800
variable {A : Cover.Family} {B : NewtonExtended} {q : Settings} {n : ℕ} {t u p d U C D G L r b s : ℝ}

/-- Polynomial accounting in R = N^γ₀. Exponents are deliberately coarse. -/
structure Under (r x : ℝ) (j : ℕ) : Prop where
  two : 2 ≤ r
  nn : 0 ≤ x
  le : x ≤ r^j

namespace Under
variable {x y : ℝ} {k l : ℕ} (h : Under r x k)
include h
lemma one : 1 ≤ r := le_trans (by norm_num : (1:ℝ) ≤ 2) h.two
lemma raise (hl : k ≤ l) : Under r x l :=
  ⟨h.two,h.nn,h.le.trans (pow_le_pow_right₀ h.one hl)⟩
lemma mul (g : Under r y l) : Under r (x*y) (k+l) :=
  ⟨h.two,mul_nonneg h.nn g.nn,(mul_le_mul h.le g.le g.nn (h.nn.trans h.le)).trans_eq (pow_add ..).symm⟩
lemma pow (l : ℕ) : Under r (x^l) (k*l) :=
  ⟨h.two,pow_nonneg h.nn _,(pow_le_pow_left₀ h.nn h.le l).trans_eq (pow_mul ..).symm⟩
lemma plus (g : Under r y l) : Under r (x+y) (max k l+1) := by
  have hu := h.raise (le_max_left k l)
  have hv := g.raise (le_max_right k l)
  refine ⟨h.two,add_nonneg h.nn g.nn,(add_le_add hu.le hv.le).trans ?_⟩
  rw [← mul_two,pow_succ]
  exact mul_le_mul_of_nonneg_left h.two (h.nn.trans hu.le)
lemma join (g : Under r y l) : Under r (max x y) (max k l) :=
  ⟨h.two,h.nn.trans (le_max_left _ _),max_le (h.raise (le_max_left k l)).le
    (g.raise (le_max_right k l)).le⟩
lemma root : Under r (Real.sqrt x) k :=
  ⟨h.two,Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr
    ⟨h.nn.trans h.le,h.le.trans (le_self_pow₀ (one_le_pow₀ h.one) (by decide))⟩⟩
lemma quotient (hy : 1 ≤ y) : Under r (x/y) k :=
  ⟨h.two,div_nonneg h.nn (zero_le_one.trans hy),(div_le_self h.nn hy).trans h.le⟩
end Under

structure Fit (B : NewtonExtended) (r : ℝ) : Prop where
  num : 300 ≤ r
  field : B.C0+B.Emax ≤ r
  density : B.Cf ≤ r
  ball : unitBallVolumeR3 ≤ r
  ball' : 4*Real.pi/3 ≤ r

theorem fit_eventual (B : NewtonExtended) : ∀ᶠ n in atTop, Fit B (width n) := by
  have h : Tendsto width atTop atTop :=
    (tendsto_rpow_atTop gamma0_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop 300),
    h.eventually (eventually_ge_atTop (B.C0+B.Emax)),h.eventually (eventually_ge_atTop B.Cf),
    h.eventually (eventually_ge_atTop unitBallVolumeR3),
    h.eventually (eventually_ge_atTop (4*Real.pi/3))] with n a b c d e
  exact ⟨a,b,c,d,e⟩

namespace Fit
variable (h : Fit B r)
include h
lemma low : 2 ≤ r := by linarith [h.num]
lemma elm {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ r) : Under r x 1 :=
  ⟨h.low,h₁,by rwa [pow_one]⟩
lemma const {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ 300) : Under r x 1 := h.elm h₁ (h₂.trans h.num)
lemma self : Under r r 1 := h.elm (by linarith [h.num]) le_rfl
lemma cf : Under r B.Cf 1 := h.elm B.hCf.le h.density
lemma ball₃ : Under r unitBallVolumeR3 1 := h.elm ENNReal.toReal_nonneg h.ball
lemma c₀ : Under r B.C0 1 := h.elm (zero_le_one.trans B.hC0)
  ((le_add_of_nonneg_right B.hEmax).trans h.field)
lemma ext : Under r B.Emax 1 := h.elm B.hEmax
  ((le_add_of_nonneg_left (zero_le_one.trans B.hC0)).trans h.field)
lemma one : Under r 1 1 := h.const zero_le_one (by norm_num)
lemma two : Under r 2 1 := h.const (by norm_num) (by norm_num)
lemma three : Under r 3 1 := h.const (by norm_num) (by norm_num)
lemma radius : Under r (testRadius B r) 5 := by
  have hd : Under r (diam r) 2 :=
    (h.const (by norm_num : (0:ℝ) ≤ 10) (by norm_num)).join (h.two.mul h.self)
  exact h.two.mul ((hd.plus h.three).plus h.ext)
end Fit


end
end NewtonI.Fan
