import NewtonI.Cover.Frequency

/-! Borel comparison paths, frequencies and weights. The factor of
four is uniform across an occupied cell and for the whole window. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace Classical
open CoulombR3.Section1
namespace NewtonI.Cover.Family
open Tube Binary Pair Kepler
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3400
set_option synthInstance.maxSize 8192
variable (A : Family) {x y : Two} {u : ℝ}

def Ω (x : Two) := Binary.weight A.T (A.D.y x) (A.D.u x)
lemma ω_eq (x : Two) (t : ℝ) :
    A.Ω x t = if A.escape x then 1 else 1+(A.freq x*Real.sqrt ‖A.D.y x t‖)⁻¹ := by
  unfold escape
  rfl

lemma trace_meas : Measurable (fun z : A.I × Two => A.D.trace z.2 z.1) :=
  measurable_uncurry_of_continuous_of_measurable
    (u:=fun v : A.I => A.D.atTime v.val)
    (fun x => (A.D.cont x).domRestrict) (fun u => (A.D.fixed_cont u.property).measurable)

lemma freq_meas : Measurable A.freq :=
  (measurable_const.max A.energy_meas.neg).sqrt

lemma omega_meas : Measurable (fun z : A.I × Two => A.Ω z.2 z.1) := by
  have he : MeasurableSet {z : A.I × Two | A.escape z.2} := A.escape_meas.preimage measurable_snd
  have hy : Measurable (fun z : A.I × Two => A.D.y z.2 z.1) :=
    (relX_cont A.S).measurable.comp A.trace_meas
  simp_rw [ω_eq]
  exact Measurable.ite he measurable_const
    (measurable_const.add (((A.freq_meas.comp measurable_snd).mul hy.norm.sqrt).inv))

lemma omega_compare (hx : x ∈ A.valid) (hy : y ∈ A.valid) (he : A.key x = A.key y)
    (hu : u ∈ A.I) : A.Ω x u ≤ 4*A.Ω y u := by
  rw [A.ω_eq,A.ω_eq]
  have hr := A.same_regime he
  by_cases h : A.escape x
  · simp only [h,hr.mp h,ite_true]; norm_num
  have h' := mt hr.mpr h
  simp only [h,h',ite_false]
  have h₀ : 0 < A.freq x := zero_lt_one.trans_le (freq_one _)
  have h₁ : 0 < A.freq y := zero_lt_one.trans_le (freq_one _)
  have h₂ := (A.survives hx).orbit.pos u hu
  have h₃ := (A.survives hy).orbit.pos u hu
  have hs : Real.sqrt ‖A.D.y y u‖ ≤ 2*Real.sqrt ‖A.D.y x u‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt h₂.le,Real.sq_sqrt h₃.le]
    linarith only [A.radius_close hx hy he hu,h₂]
  have h₄ := mul_le_mul (A.frequency_close hx hy he) hs (Real.sqrt_nonneg _) (by positivity)
  let a := A.freq x*Real.sqrt ‖A.D.y x u‖
  let b := A.freq y*Real.sqrt ‖A.D.y y u‖
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have h₅ : b ≤ 4*a := by unfold a b; linarith only [h₄]
  have h₆ : a⁻¹ ≤ 4*b⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hb,mul_comm,← div_eq_mul_inv,div_le_iff₀ ha]
    exact h₅
  change 1+a⁻¹ ≤ 4*(1+b⁻¹)
  linarith only [h₆]

end
end NewtonI.Cover.Family
