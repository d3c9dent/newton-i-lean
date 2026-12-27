import NewtonI.Weights.Near
import NewtonI.Weights.Square

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

open Pair
namespace Pulse
variable (P : Pulse) {t : ℝ}

def Tail (τ : ℝ) := ∀ d : ℝ, 0 < d →
  (∫ x in P.J ∩ {t | d ≤ |t-τ|}, P.i x) ≤ 28800*(P.N*d)^((-1:ℝ)/3)

lemma balance {z : ℝ} (hz : 0 < z) :
    let a := (z/P.N)^(1/3:ℝ)
    (a/z)*z+2*z⁻¹*(P.m/(a/z)^2) + 28800*(P.N*z⁻¹)^((-1:ℝ)/3) = 28803*a := by
  intro a
  have hn := P.nn
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hz hn) _
  have he : a^3 = z/P.N := by
    unfold a
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ z/P.N),
      show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,Real.rpow_one]
  have h₁ : (P.N*z⁻¹)^((-1:ℝ)/3) = a := by
    rw [neg_div,Real.rpow_neg (by positivity : 0 ≤ P.N*z⁻¹),← Real.inv_rpow (mul_pos hn (inv_pos.mpr hz)).le,mul_inv_rev,inv_inv,
      ← div_eq_mul_inv]
  have h₂ : P.m/(a/z)^2 = a*z := by
    have hm : P.m = a^3/z := by rw [he,m]; field_simp
    rw [hm]; field_simp
  rw [h₁,h₂]
  field_simp
  ring

theorem cube {τ : ℝ} (h : P.Tail τ) {B : Set ℝ} (hB : MeasurableSet B) (hs : B ⊆ P.J) :
    (∫ t in B, P.i t) ≤ 28803*((∫ t in B, P.D t)/P.N)^(1/3:ℝ) := by
  let z := ∫ t in B, P.D t
  have hn := P.nn
  have hn' : 0 ≤ z := setIntegral_nonneg hB (fun _ ht => P.D_nn (hs ht))
  rcases hn'.eq_or_lt with hz|hz
  · exact (P.zero_charge hB hs hz.symm).trans (by change 0 ≤ 28803*(z/P.N)^(1/3:ℝ); positivity)
  let d := z⁻¹
  let a := (z/P.N)^(1/3:ℝ)
  let E := Icc (τ-d) (τ+d)
  have hd : 0 < d := inv_pos.mpr hz
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hz hn) _
  have he : B \ E ⊆ P.J ∩ {t | d ≤ |t-τ|} := by
    intro x hx
    refine ⟨hs hx.1,?_⟩
    change d ≤ |x-τ|
    apply le_of_not_gt
    intro he
    have ho := abs_lt.mp he
    exact hx.2 ⟨by linarith,by linarith⟩
  have hf : IntegrableOn P.i (P.J ∩ {t | d ≤ |t-τ|}) := P.interval inter_subset_left P.ci
  have hh := setIntegral_mono_set hf (Eventually.of_forall P.i_nn) (Eventually.of_forall
    fun _ hx => he hx)
  rw [← integral_inter_add_sdiff (t:=E) measurableSet_Icc (P.interval hs P.ci)]
  exact (add_le_add (P.near (τ:=τ) hB hs hd (div_pos ha hz)) (hh.trans (h d hd))).trans_eq
    (P.balance hz)

end Pulse

end
end NewtonI.Weights
