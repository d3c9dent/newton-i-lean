import NewtonI.Moment.Envelope

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Moment
noncomputable section
set_option maxHeartbeats 950000

open scoped Interval
variable {a b c t u E m : ℝ}

structure Load (a b : ℝ) where
  c : ℝ
  f : ℝ → ℝ
  order : a ≤ b
  integrable : IntervalIntegrable f volume a b
  nn : ∀ t ∈ Icc a b, 0 ≤ f t

namespace Load
variable (L H : Load a b)

def M (z : ℝ) := ∫ t in a..b, |t-z| * L.f t
abbrev size := 1+L.M a
abbrev growth := ramp a L.c (L.M a)
abbrev W (t : ℝ) := tax a L.c (L.M a) t * L.f t
abbrev W₂ (t : ℝ) := L.W t+H.W t
abbrev G (t : ℝ) := line a L.c (L.M a) t * H.growth t
abbrev P := L.size*H.size
abbrev loss := 2 + L.M L.c + H.M H.c

lemma M_nn (z : ℝ) : 0 ≤ L.M z := intervalIntegral.integral_nonneg L.order fun _ ht =>
  mul_nonneg (abs_nonneg _) (L.nn _ ht)
lemma size_one : 1 ≤ L.size := le_add_of_nonneg_right (L.M_nn _)
lemma size_pos : 0 < L.size := zero_lt_one.trans_le L.size_one
lemma price_one : 1 ≤ L.P H := one_le_mul_of_one_le_of_one_le L.size_one H.size_one
lemma price_pos : 0 < L.P H := zero_lt_one.trans_le (L.price_one H)
lemma loss_pos : 0 < L.loss H := by unfold loss; linarith [L.M_nn L.c,H.M_nn H.c]

lemma W_nn (ht : t ∈ Icc a b) : 0 ≤ L.W t :=
  mul_nonneg (tax_nn L.c (L.M_nn _) ht.1) (L.nn _ ht)
lemma W₂_nn (ht : t ∈ Icc a b) : 0 ≤ L.W₂ H t := add_nonneg (L.W_nn ht) (H.W_nn ht)
lemma W_int : IntervalIntegrable L.W volume a b :=
  L.integrable.continuousOn_mul (by unfold tax; fun_prop)
lemma W₂_int : IntervalIntegrable (L.W₂ H) volume a b := L.W_int.add H.W_int

lemma W_total : (∫ t in a..b, L.W t) ≤ L.M L.c + 1 := by
  have he : (∫ t in a..b, L.W t) =
      ∫ t in a..b, |t-L.c| * L.f t + |t-a| * L.f t / L.size := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le L.order] at hx
    simp only [W,tax,size,abs_of_nonneg (sub_nonneg.mpr hx.1),add_mul,div_mul_eq_mul_div]
  have hi (z : ℝ) : IntervalIntegrable (fun t => |t-z| * L.f t) volume a b :=
    L.integrable.continuousOn_mul (by fun_prop)
  rw [he,intervalIntegral.integral_add (hi L.c) ((hi a).div_const _),
    intervalIntegral.integral_div]
  apply add_le_add le_rfl
  rw [div_le_iff₀ L.size_pos,one_mul]
  exact le_add_of_nonneg_left zero_le_one

lemma W₂_total : (∫ t in a..b, L.W₂ H t) ≤ L.loss H := by
  unfold W₂
  rw [intervalIntegral.integral_add L.W_int H.W_int]
  unfold loss
  linarith only [L.W_total,H.W_total]

lemma G_flip (t : ℝ) : L.G H t = H.G L t := by
  unfold G line growth
  ring
lemma G_min (ht : a ≤ t) : t-a ≤ L.G H t := by
  have h := one_le_mul_of_one_le_of_one_le (ramp_one (c:=L.c) (L.M_nn a) ht)
    (ramp_one (c:=H.c) (H.M_nn a) ht)
  rw [G,line,mul_assoc]
  exact le_mul_of_one_le_right (sub_nonneg.mpr ht) h
lemma G_nn (ht : a ≤ t) : 0 ≤ L.G H t := (sub_nonneg.mpr ht).trans (L.G_min H ht)
lemma G_meas : Measurable (L.G H) := by
  unfold G growth line ramp delay
  fun_prop

lemma gap_bound (hu : a ≤ u) (ht : u ≤ t) :
    (t-u)*L.G H u ≤ tax a L.c (L.M a) u * L.G H t := by
  rw [G,G,← mul_assoc,← mul_assoc]
  have hn := (tax_nn L.c (L.M_nn a) hu)
  exact mul_le_mul (gap (L.M_nn _) hu ht) (ramp_le (H.M_nn _) hu ht)
    (ramp_pos (H.M_nn _) hu).le (mul_nonneg hn (mul_nonneg
      (sub_nonneg.mpr (hu.trans ht)) (ramp_pos (L.M_nn _) (hu.trans ht)).le))

lemma total_bound (ht : a ≤ t) : L.G H t ≤ tax a L.c (L.M a) t * L.P H := by
  rw [P,← mul_assoc]
  exact mul_le_mul (line_cap _ (L.M_nn _) ht) (ramp_cap (H.M_nn _) ht)
    (ramp_pos (H.M_nn _) ht).le (mul_nonneg (tax_nn _ (L.M_nn _) ht) L.size_pos.le)
end Load

end
end NewtonI.Moment
