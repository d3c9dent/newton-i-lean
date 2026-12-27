import NewtonI.Moment.Integral

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Dress
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Interval
set_option maxRecDepth 3500
variable {a b t u v r M B p c d ξ : ℝ} {ι : Type} [Fintype ι]

/-- Positive scalar coefficient with a small first moment, allowing a large
total impulse. No relation between the different centres is required. -/
structure Charge (a b : ℝ) where
  f : ℝ → ℝ
  m : ℝ
  τ : ℝ
  cont : ContinuousOn f (Icc a b)
  pos : ∀ u ∈ Icc a b, 0 ≤ f u
  mn : 0 ≤ m
  cost : (∫ u in a..b, f u) ≤ m
  moment : (∫ u in a..b, |u-τ| *f u) ≤ 1/4

def gap (r t u : ℝ) := min (t-u) r⁻¹
lemma gap_nn (hr : 0 < r) (hu : u ≤ t) : 0 ≤ gap r t u :=
  le_min (sub_nonneg.mpr hu) (inv_nonneg.mpr hr.le)
lemma gap_mono (r : ℝ) (h : v ≤ t) (u : ℝ) : gap r v u ≤ gap r t u :=
  min_le_min (sub_le_sub_right h u) le_rfl
lemma gap_upper (r t u : ℝ) : gap r t u ≤ r⁻¹ := min_le_right _ _
lemma gap_le (r t u : ℝ) : gap r t u ≤ t-u := min_le_left _ _
lemma gap_cont (r t : ℝ) : Continuous (gap r t) := by unfold gap;fun_prop

lemma partial_mass {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) (hp : ∀ u ∈ Icc a b, 0 ≤ f u)
    (ht : t ∈ Icc a b) :
    (∫ u in a..t, f u) ≤ ∫ u in a..b, f u :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    ((ae_restrict_mem measurableSet_Ioc).mono (fun u hu => hp u (Ioc_subset_Icc_self hu)))
    (hc.intervalIntegrable_of_Icc (ht.1.trans ht.2))

lemma initial_int {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    IntervalIntegrable f volume a t :=
  (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

namespace Charge
variable (D : Charge a b)
def q (t : ℝ) := 2+4*D.m*max (t-D.τ) 0
def g (t : ℝ) := D.q t * D.f t
def slope (r t u : ℝ) := gap r t u * D.g u
def frozen (r t v : ℝ) := 1 + ∫ u in a..v, D.slope r t u
def factor (r t : ℝ) := D.frozen r t t

lemma cq : Continuous D.q := by unfold q;fun_prop
lemma cg : ContinuousOn D.g (Icc a b) := D.cq.continuousOn.mul D.cont
lemma cm : ContinuousOn (fun u => |u-D.τ| *D.f u) (Icc a b) :=
  (continuousOn_id.sub continuousOn_const).abs.mul D.cont
lemma cs (r t : ℝ) : ContinuousOn (D.slope r t) (Icc a b) :=
  (gap_cont r t).continuousOn.mul D.cg

lemma qp (u : ℝ) : 0 ≤ D.q u := by unfold q; have := D.mn;positivity
lemma gp (hu : u ∈ Icc a b) : 0 ≤ D.g u := mul_nonneg (D.qp _) (D.pos u hu)
lemma sp (hr : 0 < r) (hu : u ∈ Icc a b) (he : u ≤ t) : 0 ≤ D.slope r t u :=
  mul_nonneg (gap_nn hr he) (D.gp hu)

lemma total (ht : t ∈ Icc a b) : (∫ u in a..t, D.g u) ≤ 3*D.m := by
  have ha := ht.1.trans ht.2
  apply (partial_mass D.cg (fun _ => D.gp) ht).trans
  have hi := D.cont.intervalIntegrable_of_Icc (μ:=volume) ha
  have hj := D.cm.intervalIntegrable_of_Icc (μ:=volume) ha
  apply (intervalIntegral.integral_mono_on ha (D.cg.intervalIntegrable_of_Icc ha)
    ((hi.const_mul 2).add (hj.const_mul (4*D.m))) ?_).trans
  · rw [intervalIntegral.integral_add (hi.const_mul 2) (hj.const_mul (4*D.m)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    linarith [D.cost,mul_le_mul_of_nonneg_left D.moment D.mn]
  intro u hu
  have hh : max (u-D.τ) 0 ≤ |u-D.τ| := max_le (le_abs_self _) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hh (by have := D.mn;positivity : 0 ≤ 4*D.m)) 2)
    (D.pos _ hu)).trans ?_
  exact le_of_eq (by ring)
end Charge

end
end NewtonI.Dress
