import NewtonI.Series.Summation

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Series
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3500
variable {ι : Type*} {k m : ℕ} {S : Finset ι} {w : ι → ℝ} {N c L ξ z : ℝ}

open Dress
variable {T B : ℝ}

def Allowance (N c ξ : ℝ) :=
  Sizes N c ξ ∧ 2049*Real.log N ≤ N^(ξ/4)

lemma allowance_eventual (hc : 0 < c) (hu : c ≤ 1) (hp : 0 < ξ) (hx : ξ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Allowance n c ξ := by
  filter_upwards [eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually
    (CoulombR3.Section2.eventually_log_lt_power (show 0 < ξ/4 by positivity) (by norm_num : (0:ℝ)<2049)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1/c))] with n hn h hl
  refine ⟨⟨by exact_mod_cast hn,hc,hu,hp,hx,?_⟩,h.le⟩
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp hl

lemma six (h : Allowance N c ξ) (hb : 1 ≤ B) (hs : B ≤ N^(ξ/8)) (ht : T ≤ 1) :
    B + B * (2*B^3*Real.exp (rate N ξ*T) * (headBound N ξ)^4) *
      (4 * massBound N ξ) ≤ N^(6*ξ) := by
  have hn := h.1.positive
  have hl := (one_lt_log_of_three_le h.1.n).le
  have hx := h.1.x
  have hr := h.1.rate_pos
  have hi := h.1.large
  have he : Real.exp (rate N ξ*T) ≤ N^(ξ/4) := by
    rw [Real.rpow_def_of_pos hn]
    apply Real.exp_le_exp.mpr
    exact (mul_le_of_le_one_right hr.le ht).trans_eq (by unfold rate;ring)
  have hg : 1 ≤ N^(ξ/4) := Real.one_le_rpow (by linarith [h.1.n]) (by positivity)
  have hB := zero_le_one.trans hb
  have hy := zero_le_one.trans hi
  have hz := zero_le_one.trans hl
  have h₁ : B ≤ Real.log N * (N^(ξ/8))^4 * N^(ξ/4) * (N^ξ)^5 := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hi))
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hg)
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hl)
    exact hs.trans (le_self_pow₀ (hb.trans hs) (by norm_num))
  unfold headBound massBound
  calc
    _ ≤ B + N^(ξ/8) * (2*(N^(ξ/8))^3*N^(ξ/4) * (4*N^ξ)^4) *
        (4 * (Real.log N * N^ξ)) := by gcongr
    _ ≤ (2049*Real.log N) * (N^(ξ/8))^4 * N^(ξ/4) * (N^ξ)^5 := by linarith only [h₁]
    _ ≤ N^(ξ/4) * (N^(ξ/8))^4 * N^(ξ/4) * (N^ξ)^5 := by gcongr;exact h.2
    _ = _ := by
      rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn,
        ← Real.rpow_add hn,← Real.rpow_add hn]
      congr 1
      push_cast
      ring

lemma paid {I : Type} [Fintype I] (D : I → Charge 0 T) (h : Allowance N c ξ)
    (hb : 1 ≤ B) (hs : B ≤ N^(ξ/8)) (ht : T ≤ 1)
    (hp : price D (rate N ξ) ≤ (headBound N ξ)^4)
    (hm : sumMass D ≤ 4*massBound N ξ) :
    bound D (rate N ξ) B ≤ N^(6*ξ) := by
  have := zero_le_one.trans hb
  have := mass_nn (D:=D)
  have := zero_le_one.trans (price_ge D h.1.rate_pos)
  apply le_trans _ (six h hb hs ht)
  unfold bound
  gcongr

end
end NewtonI.Series
