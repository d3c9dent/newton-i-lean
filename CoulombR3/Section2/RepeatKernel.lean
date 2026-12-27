import CoulombR3.Section2.LocalTheorem
import CoulombR3.Section2.LocalMain
import CoulombR3.Section1.Secant

open MeasureTheory Set
open scoped Interval
namespace CoulombR3.Section2.Repeat
open CoulombR3.Section1
noncomputable section
variable {N K s : ℝ} {r q : ℝ → ℝ}

def moment (K N s : ℝ) (r q : ℝ → ℝ) (z : ℝ) :=
  ∫ t in Icc (0 : ℝ) s, |t-z| * secantKernel K N (r t) (q t)
def cost (K N s : ℝ) (r q : ℝ → ℝ) := ⨅ z, moment K N s r q z
def mass (N : ℝ) (r : ℝ → ℝ) (J : Set ℝ) := ∫ t in J, (N * r t ^ 3)⁻¹
def impulse (N s : ℝ) (r : ℝ → ℝ) := ∫ t in Icc (0 : ℝ) s, (N * r t ^ 2)⁻¹

structure Regular (s : ℝ) (r : ℝ → ℝ) : Prop where
  cont : ContinuousOn r (Icc 0 s)
  pos : ∀ t ∈ Icc 0 s, 0 < r t

variable (hN : 0 < N) (hK : 0 ≤ K) (hr : Regular s r) (hq : Regular s q)
include hN hK hr hq
theorem cost_le (z : ℝ) : cost K N s r q ≤ moment K N s r q z := by
  apply ciInf_le
  refine ⟨0,?_⟩
  rintro _ ⟨w,rfl⟩
  apply setIntegral_nonneg measurableSet_Icc
  intro t ht
  unfold secantKernel
  positivity [hr.pos t ht,hq.pos t ht]

omit hN hK hr hq in
theorem symm : cost K N s r q = cost K N s q r := by
  unfold cost moment secantKernel
  congr 1
  funext z
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  rw [mul_right_comm N, add_comm]

omit hK in
theorem continuous (K : ℝ) :
    ContinuousOn (fun t => secantKernel K N (r t) (q t)) (Icc 0 s) :=
  (continuousOn_const.div ((continuousOn_const.mul hr.cont).mul hq.cont)
    (fun t ht => (mul_pos (mul_pos hN (hr.pos t ht)) (hq.pos t ht)).ne')).mul
      ((hr.cont.inv₀ fun t ht => (hr.pos t ht).ne').add (hq.cont.inv₀ fun t ht => (hq.pos t ht).ne'))

theorem one (hs : 0 ≤ s) {p Q c τ : ℝ}
    (hp : 0 < p) (hQ : 0 < Q) (hc : 0 < c)
    (lo : ∀ t ∈ Icc 0 s, c * (p + Q * |t-τ|) ≤ r t) :
    moment K N s r q τ ≤ K / c * (Real.sqrt (impulse N s r * impulse N s q) + impulse N s q) / Q := by
  have he (f : ℝ → ℝ) : (∫ t in (0 : ℝ)..s, f t) = ∫ t in Icc (0 : ℝ) s, f t := by
    rw [intervalIntegral.integral_of_le hs,integral_Icc_eq_integral_Ioc]
  unfold moment
  rw [← he]
  refine (lemma_2_3_mixedpulse_onetau hN hp hQ hc hs hK hr.cont hq.cont lo hq.pos
    ((continuous hN hr hq K).intervalIntegrable_of_Icc hs) ?_ (he _).le (he _).le).trans_eq ?_
  · intro t ht
    have := hr.pos t ht
    have := hq.pos t ht
    unfold secantKernel
    field_simp
    exact le_of_eq (by ring)
  · unfold impulse
    ring

omit hr hq in
theorem young {x y b : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) (hb1 : b ≤ 1) :
    secantKernel K N x y ≤ 2*K * ((b^2)⁻¹ * (N*x^3)⁻¹ + b * (N*y^3)⁻¹) := by
  have aux : y^2*x + y*x^2 ≤ 2 * (y^3 / b^2 + b*x^3) := by
    by_cases h : y ≤ b*x
    · have h' : y ≤ x := h.trans (mul_le_of_le_one_left hx.le hb1)
      have h1 : y^2*x ≤ y*x^2 := by nlinarith [mul_le_mul_of_nonneg_left h' (mul_pos hx hy).le]
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x),show 0 ≤ y^3/b^2 by positivity]
    · have h' : b*x ≤ y := le_of_not_ge h
      have h1 : b^2*x ≤ y := by nlinarith [mul_le_mul_of_nonneg_right (show b^2 ≤ b by nlinarith) hx.le]
      have h2 : b^2*x^2 ≤ y^2 := by nlinarith [pow_le_pow_left₀ (mul_pos hb hx).le h' 2]
      have h3 : y^2*x + y*x^2 ≤ 2*(y^3/b^2) := by
        rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg y),mul_le_mul_of_nonneg_right h2 hy.le]
      nlinarith [show 0 ≤ b*x^3 by positivity]
  unfold secantKernel
  calc
    _ = K / (N*x^3*y^3) * (y^2*x + y*x^2) := by field_simp
    _ ≤ K / (N*x^3*y^3) * (2 * (y^3 / b^2 + b*x^3)) :=
      mul_le_mul_of_nonneg_left aux (by positivity)
    _ = _ := by field_simp

theorem part {B : Set ℝ} (meas : MeasurableSet B) (sub : B ⊆ Icc 0 s)
    {z d b : ℝ} (hd : 0 ≤ d) (win : ∀ t ∈ B, |t-z| ≤ d) (hb : 0 < b) (hb1 : b ≤ 1) :
    (∫ t in B, |t-z| * secantKernel K N (r t) (q t)) ≤
      d * (2*K * ((b^2)⁻¹ * mass N r B + b * mass N q B)) := by
  have int {f : ℝ → ℝ} (hf : Regular s f) :
      IntegrableOn (fun t => (N*f t^3)⁻¹) B := by
    have hc : ContinuousOn (fun t => (N*f t^3)⁻¹) (Icc 0 s) :=
      (continuousOn_const.mul (hf.cont.pow 3)).inv₀ fun t ht =>
        (mul_pos hN (pow_pos (hf.pos t ht) 3)).ne'
    exact (hc.integrableOn_compact isCompact_Icc).mono_set sub
  have hcont : ContinuousOn (fun t => |t-z| * secantKernel K N (r t) (q t)) (Icc 0 s) :=
    (continuousOn_id.sub continuousOn_const).abs.mul (continuous hN hr hq K)
  unfold mass
  rw [← integral_const_mul,← integral_const_mul b,← integral_add ((int hr).const_mul _)
    ((int hq).const_mul _),← integral_const_mul,← integral_const_mul]
  apply setIntegral_mono_on ((hcont.integrableOn_compact isCompact_Icc).mono_set sub)
    ((((int hr).const_mul _).add ((int hq).const_mul _)).const_mul _ |>.const_mul _) meas
  intro t ht
  have hx := hr.pos t (sub ht)
  have hy := hq.pos t (sub ht)
  exact mul_le_mul (win t ht) (young hN hK hx hy hb hb1) (by unfold secantKernel; positivity) hd

theorem window {z d b : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (hb1 : b ≤ 1)
    (ht : ∀ t ∈ Icc 0 s, |t-z| ≤ 2) :
    let J := Icc 0 s
    let W := {t : ℝ | |t-z| ≤ d}
    cost K N s r q ≤ d * (2*K * (mass N r (J ∩ W) + mass N q (J ∩ W))) +
      2 * (2*K * ((b^2)⁻¹ * mass N r (J \ W) + b * mass N q (J \ W))) := by
  intro J W
  have hw : MeasurableSet W := measurableSet_le (by fun_prop) measurable_const
  have hc : ContinuousOn (fun t => |t-z| * secantKernel K N (r t) (q t)) J :=
    (continuousOn_id.sub continuousOn_const).abs.mul (continuous hN hr hq K)
  refine (cost_le hN hK hr hq z).trans ?_
  unfold moment
  rw [← integral_inter_add_sdiff hw (hc.integrableOn_compact isCompact_Icc)]
  apply add_le_add
  · simpa only [one_pow,inv_one,one_mul] using part hN hK hr hq
      (measurableSet_Icc.inter hw) inter_subset_left hd
      (fun t ht => show |t-z| ≤ d from ht.2) zero_lt_one le_rfl
  · exact part hN hK hr hq (measurableSet_Icc.diff hw) sdiff_subset
      (by norm_num) (fun t h => ht t h.1) hb hb1

end
end CoulombR3.Section2.Repeat
