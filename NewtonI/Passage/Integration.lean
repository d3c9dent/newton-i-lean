import NewtonI.Passage.Side

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

/-! Elementary majorants on finite sides. All comparisons also hold
when the split time is later than the end of the accessible side. -/
namespace Integrate
variable {f : ℝ → ℝ} {a b c d l A B C z : ℝ}

lemma on_sub (h : ContinuousOn f (Icc 0 l)) (ha : 0 ≤ a) (hb : b ≤ l) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (h.integrableOn_Icc.mono_set (Icc_subset_Icc ha hb))

lemma split (h : ContinuousOn f (Icc 0 l)) (ha : 0 ≤ a) (hl : a ≤ l) (had : a ≤ d)
    (hB : 0 ≤ B)
    (hf : ∀ b ∈ Icc a l, b ≤ d → (∫ x in a..b, f x) ≤ A)
    (hg : d ≤ l → (∫ x in d..l, f x) ≤ B) :
    (∫ x in a..l, f x) ≤ A+B := by
  rcases le_total d l with hd|hd
  · rw [← intervalIntegral.integral_add_adjacent_intervals (on_sub h ha hd had)
      (on_sub h (ha.trans had) le_rfl hd)]
    exact add_le_add (hf d ⟨had,hd⟩ le_rfl) (hg hd)
  · exact (hf l ⟨hl,le_rfl⟩ hd).trans (le_add_of_nonneg_right hB)

lemma const (h : ContinuousOn f (Icc 0 l)) (hl : 0 ≤ l) (hd : 0 ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x ∈ Icc 0 l, x ≤ d → f x ≤ A)
    (hg : d ≤ l → (∫ x in d..l, f x) ≤ B) :
    (∫ x in (0:ℝ)..l, f x) ≤ A*d+B := by
  apply split h le_rfl hl hd hB _ hg
  intro b hb hbd
  apply (intervalIntegral.integral_mono_on hb.1 (on_sub h le_rfl hb.2 hb.1)
    (intervalIntegrable_const (c:=A))
    (fun x hx => hf x (Icc_subset_Icc_right hb.2 hx) (hx.2.trans hbd))).trans
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hbd hA

lemma log (h : ContinuousOn f (Icc 0 l)) (ha : 0 < a) (hb : b ≤ l)
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, f x ≤ C*x⁻¹) :
    (∫ x in a..b, f x) ≤ C*Real.log (b/a) := by
  have hi : ContinuousOn (fun x : ℝ => C*x⁻¹) (Icc a b) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun _ hx => (ha.trans_le hx.1).ne')
  have he := intervalIntegral.integral_mono_on hab (on_sub h ha.le hb hab)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi.integrableOn_Icc) hf
  rwa [intervalIntegral.integral_const_mul,integral_inv_of_pos ha (ha.trans_le hab)] at he

lemma power (h : ContinuousOn f (Icc 0 l)) (hd : 0 < d) (hl : d ≤ l)
    (hc : 0 ≤ C) (hz : z < -1)
    (hf : ∀ x ∈ Icc d l, f x ≤ C*x^z) :
    (∫ x in d..l, f x) ≤ C * (d^(z+1) / (-(z+1))) := by
  have hi : ContinuousOn (fun x : ℝ => C*x^z) (Icc d l) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx => Or.inl (hd.trans_le hx.1).ne'))
  apply (intervalIntegral.integral_mono_on hl (on_sub h hd.le le_rfl hl)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr hi.integrableOn_Icc) hf).trans
  have hn : (0:ℝ) ∉ uIcc d l := by
    rw [uIcc_of_le hl]; exact fun hx => hd.not_ge hx.1
  rw [intervalIntegral.integral_const_mul,integral_rpow (.inr ⟨hz.ne,hn⟩)]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [div_neg,← neg_div,div_eq_mul_inv,div_eq_mul_inv]
  apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr (by linarith))
  linarith [Real.rpow_nonneg (hd.le.trans hl) (z+1)]

lemma inverse_two (h : ContinuousOn f (Icc 0 l)) (hd : 0 < d) (hl : d ≤ l)
    (hc : 0 ≤ C) (hf : ∀ x ∈ Icc d l, f x ≤ C*(x^2)⁻¹) :
    (∫ x in d..l, f x) ≤ C/d := by
  have he := power h hd hl hc (show (-2:ℝ) < -1 by norm_num) fun x hx => by
    rw [Real.rpow_neg (hd.le.trans hx.1),Real.rpow_ofNat]
    exact hf x hx
  norm_num [div_eq_mul_inv] at he ⊢
  simpa [Real.rpow_neg_one] using he

lemma inverse_three (h : ContinuousOn f (Icc 0 l)) (hd : 0 < d) (hl : d ≤ l)
    (hc : 0 ≤ C) (hf : ∀ x ∈ Icc d l, f x ≤ C*(x^3)⁻¹) :
    (∫ x in d..l, f x) ≤ C/(2*d^2) := by
  have he := power h hd hl hc (show (-3:ℝ) < -1 by norm_num) fun x hx => by
    rw [Real.rpow_neg (hd.le.trans hx.1),Real.rpow_ofNat]
    exact hf x hx
  norm_num at he
  exact he.trans_eq (by field_simp)

end Integrate

end
end NewtonI.Passage
