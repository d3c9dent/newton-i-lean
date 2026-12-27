import NewtonI.Transfer.Convex
import NewtonI.Pair.WorkGain

/-! The escaping regime of p:binarytransfer. The separation estimate
is stated with integer powers to avoid inverting a fractional power at
the minimum. Both directions include a minimum at a time endpoint. -/
open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Pair
open Transfer
noncomputable section
set_option maxHeartbeats 800000

def largeSpeed (T : ℝ) := 1000000 / T
def largeEnergy (T : ℝ) := (largeSpeed T)^2 / 2
def Far (T : ℝ) (y u : ℝ → R3) := 1 ≤ ‖y 0‖ ∧ 3*T*‖u 0‖ ≤ ‖y 0‖

structure Escape (T a τ : ℝ) (y : ℝ → R3) : Prop where
  time : τ ∈ Icc 0 T
  minimal : ∀ t ∈ Icc 0 T, ‖y τ‖ ≤ ‖y t‖
  parabolic : ∀ t ∈ Icc 0 T, 2*(t-τ)^2 ≤ ‖y t‖^3
  ballistic : ∀ t ∈ Icc 0 T, a^2*(t-τ)^2 ≤ 4*‖y t‖^2

namespace Orbit
variable {T H a : ℝ} {y u F : ℝ → R3} (o : Orbit T 1 H y u 0 F)
include o

omit o in
lemma fast_test (ht : 0 < T) (hT : T ≤ 1) (hh : H*T^2 ≤ 1/64)
    (hf : ¬ Far T y u) (ha : largeSpeed T ≤ a) (he : en 1 y u 0 = a^2/2) :
    WorkTest T 1 H T a 0 y u 0 := by
  have hta : 1000000 ≤ T*a := by rw [mul_comm]; exact (div_le_iff₀ ht).mp ha
  have hp : 0 < a := lt_of_lt_of_le (by unfold largeSpeed; positivity) ha
  have hb : 100 ≤ a := by linarith [mul_le_of_le_one_left hp.le hT]
  refine ⟨ht,le_rfl,hh,hp,he,?_,?_,by simp,by positivity,by simp; positivity⟩
  · by_cases hr : 1 ≤ ‖y 0‖
    · have hiv := inv_anti₀ one_pos hr
      rw [inv_one] at hiv
      have hv : ‖u 0‖ ≤ (31/30)*a := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [energy_exact,he]
        linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hb 2]
      have hn := not_le.mp fun h => hf ⟨hr,h⟩
      linarith [mul_le_mul_of_nonneg_left hv ht.le]
    · linarith
  · rw [div_le_iff₀ (by positivity : 0 < T*a^3)]
    have hsq : 1 ≤ a^2 := one_le_pow₀ (by linarith)
    linarith [mul_le_mul hta hsq (by norm_num) (mul_pos ht hp).le]

lemma fast_separation (w : WorkTest T 1 H T a 0 y u 0) : ∃ τ, Escape T a τ y := by
  let r v := ‖y v‖^2
  let g v := ⟪y v,u v⟫
  let q v := 2*en 1 y u v + 2*‖y v‖⁻¹ + ⟪y v,F v⟫
  have dr (v) (hv : v ∈ Icc 0 T) : HasDerivWithinAt r (2*g v) (Icc 0 T) v :=
    o.dradius_sq hv
  have dg (v) (hv : v ∈ Icc 0 T) : HasDerivWithinAt g (q v) (Icc 0 T) v :=
    o.dvirial hv
  have hl (v) (hv : v ∈ Icc 0 T) : a^2/4 + 2*‖y v‖⁻¹ ≤ q v := by
    unfold q
    linarith [(o.workgain w hv).2.2]
  have hn (v) (hv : v ∈ Icc 0 T) : 0 ≤ q v := (by positivity : 0 ≤ a^2/4 + 2*‖y v‖⁻¹).trans (hl v hv)
  obtain ⟨τ,hτ,hs⟩ := zero_or_end (g:=g) o.time (fun v hv => (dg v hv).continuousWithinAt)
  have hmin (t) (ht : t ∈ Icc 0 T) : r τ ≤ r t := by
    linarith [tangent dr dg hn hτ ht,hs t ht]
  have hbound (t) (ht : t ∈ Icc 0 T) :
      (a^2/4 + 2*‖y t‖⁻¹)*(t-τ)^2 ≤ ‖y t‖^2 := by
    have hi := uIcc_subset_Icc hτ ht
    have hp (v) (hv : v ∈ uIcc τ t) : a^2/4 + 2*‖y t‖⁻¹ ≤ q v := by
      have hv' : ‖y v‖ ≤ ‖y t‖ :=
        le_of_sq_le_sq (below_ends dr dg hn hτ ht (hmin t ht) hv) (norm_nonneg _)
      linarith [hl v (hi hv),inv_anti₀ (o.pos _ (hi hv)) hv']
    have he := tangent (f:=r) (g:=g) (h:=q)
      (fun v hv => (dr v (hi hv)).mono hi) (fun v hv => (dg v (hi hv)).mono hi)
      hp left_mem_uIcc right_mem_uIcc
    change _ ≤ r t
    linarith [hs t ht,show 0 ≤ r τ from sq_nonneg _]
  refine ⟨τ,hτ,fun t ht => le_of_sq_le_sq (hmin t ht) (norm_nonneg _),?_,?_⟩
  · intro t ht
    have h : 2*‖y t‖⁻¹*(t-τ)^2 ≤ ‖y t‖^2 := by
      linarith [hbound t ht,mul_nonneg (sq_nonneg a) (sq_nonneg (t-τ))]
    have hp := o.pos _ ht
    field_simp at h
    linarith
  · intro t ht
    linarith [hbound t ht,show 0 ≤ ‖y t‖⁻¹*(t-τ)^2 by positivity]

theorem fast (ht : 0 < T) (hT : T ≤ 1) (hh : H*T^2 ≤ 1/64)
    (hf : ¬ Far T y u) (he : largeEnergy T ≤ en 1 y u 0) :
    ∃ a τ, largeSpeed T ≤ a ∧ en 1 y u 0 = a^2/2 ∧ Escape T a τ y := by
  let a := Real.sqrt (2*en 1 y u 0)
  unfold largeEnergy at he
  have hs : 0 ≤ 2*en 1 y u 0 := by linarith [sq_nonneg (largeSpeed T)]
  have ha : largeSpeed T ≤ a := (Real.le_sqrt (by unfold largeSpeed; positivity) hs).mpr
    (by linarith)
  have he' : en 1 y u 0 = a^2/2 := by rw [show a^2 = _ from Real.sq_sqrt hs]; ring
  obtain ⟨τ,h⟩ := o.fast_separation (fast_test ht hT hh hf ha he')
  exact ⟨a,τ,ha,he',h⟩

end Orbit
end
end NewtonI.Pair
