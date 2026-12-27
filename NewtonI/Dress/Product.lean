import NewtonI.Dress.Factor

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Dress
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Interval
set_option maxRecDepth 3500
variable {a b t u v r M B p c d ξ : ℝ} {ι : Type} [Fintype ι]

variable (D : ι → Charge a b)
def total (t : ℝ) := ∑ i, (D i).f t
def price (r : ℝ) := ∏ i, (1+3*(D i).m/r)
def weight (r t : ℝ) := ∏ i, (D i).factor r t
def major (r t v : ℝ) := ∏ i, (D i).frozen r t v
def slope (r t v : ℝ) :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, (D j).frozen r t v) * (D i).slope r t v

lemma total_nn (ht : t ∈ Icc a b) : 0 ≤ total D t :=
  Finset.sum_nonneg fun i _ => (D i).pos _ ht
lemma total_cont : ContinuousOn (total D) (Icc a b) :=
  continuousOn_finsetSum _ fun i _ => (D i).cont
lemma price_ge (hr : 0 < r) : 1 ≤ price D r :=
  Finset.one_le_prod₀ (fun i _ => le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (by norm_num) (D i).mn) hr.le))
lemma weight_ge (hr : 0 < r) (ht : t ∈ Icc a b) : 1 ≤ weight D r t :=
  Finset.one_le_prod₀ fun i _ => (D i).one hr ht
lemma weight_le (hr : 0 < r) (ht : t ∈ Icc a b) : weight D r t ≤ price D r :=
  Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans ((D i).one hr ht))
    (fun i _ => (D i).factor_le hr ht)

lemma major_cont (hab : a ≤ b) (r t : ℝ) : ContinuousOn (major D r t) (Icc a b) :=
  continuousOn_finsetProd _ fun i _ => (D i).cf r t hab
lemma slope_cont (hab : a ≤ b) (r t : ℝ) : ContinuousOn (slope D r t) (Icc a b) :=
  continuousOn_finsetSum _ fun i _ =>
    (continuousOn_finsetProd _ fun j _ => (D j).cf r t hab).mul ((D i).cs r t)

lemma derivative (r t : ℝ) (hv : v ∈ Ioo a b) :
    HasDerivAt (major D r t) (slope D r t v) v :=
  HasDerivAt.fun_finsetProd (u:=Finset.univ) (f:=fun i => (D i).frozen r t)
    (f':=fun i => (D i).slope r t v) fun i _ => (D i).tangent _ _ hv

lemma accumulated (r : ℝ) (ht : t ∈ Icc a b) :
    (∫ v in a..t, slope D r t v) = weight D r t - 1 := by
  have hh := ht.1.trans ht.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((major_cont D hh r t).mono (Icc_subset_Icc_right ht.2))
    (fun v hv => derivative D _ _ ⟨hv.1,hv.2.trans_le ht.2⟩)
    (initial_int (slope_cont D hh _ _) ht)]
  have he : major D r t a = 1 := by simp [major,Charge.frozen]
  rw [he]
  rfl

lemma slope_lower (hr : 0 < r) (ht : t ∈ Icc a b) (hv : v ∈ Icc a t) :
    gap r t v * total D v * weight D r v ≤ slope D r t v := by
  have hu := Icc_subset_Icc_right ht.2 hv
  have hgap := gap_nn hr hv.2
  rw [total,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i _
  have hj (j : ι) : 0 ≤ (D j).factor r v := zero_le_one.trans ((D j).one hr hu)
  have hh := (D i).pos v hu
  rw [weight,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  calc
    _ ≤ gap r t v * (D i).f v *
        ((∏ j ∈ Finset.univ.erase i, (D j).frozen r t v) * (D i).q v) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (Finset.prod_le_prod₀ (fun j _ => hj j)
          (fun j _ => (D j).dominate hv.2 hu)) ((D i).bound r hu) (hj i)
          (Finset.prod_nonneg (fun j _ => (hj j).trans ((D j).dominate hv.2 hu))))
        (mul_nonneg hgap hh)
    _ = _ := by unfold Charge.slope Charge.g;ring

end
end NewtonI.Dress
