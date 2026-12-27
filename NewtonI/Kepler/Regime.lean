import NewtonI.Kepler.Negative

/-! The bounded and negative energy cases of (ksregime). All constants
depend only on T and H. No lower bound for the initial radius is used
apart from its strict positivity. -/
open MeasureTheory Set Function Filter
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Kepler
open Pair
noncomputable section
set_option maxHeartbeats 900000

def base (T H : ℝ) := 8*(H+1)+largeEnergy T
def moderate (T H : ℝ) := (18*base T H+37)*Real.exp (3*(H+2))
def bound (T H : ℝ) := 8*(H+1)+base T H*(moderate T H+base T H)

structure Regime (T H q K : ℝ) (y v F : ℝ → R3) : Prop where
  orbit : Orbit T 1 H y v 0 F
  short : T ≤ 1
  freq : 1 ≤ q
  large : 1 ≤ K
  strength : H ≤ K
  radius : ∀ t ∈ Icc 0 T, q^2*‖y t‖ ≤ K
  defect : ∀ t ∈ Icc 0 T, q*|en 1 y v t+q^2| ≤ K

variable {T H q t R : ℝ} {y v F : ℝ → R3}
lemma base_large (T : ℝ) (h : 0 ≤ H) : 1 ≤ base T H := by
  unfold base largeEnergy
  linarith [sq_nonneg (largeSpeed T)]
lemma bound_large (T : ℝ) (h : 0 ≤ H) : 8*(H+1) ≤ bound T H := by
  have hb : 0 < base T H := zero_lt_one.trans_le (base_large T h)
  unfold bound moderate
  exact le_add_of_nonneg_right (by positivity)

lemma initial_monitor (ht : T ≤ 1) (hf : ¬Far T y v)
    (hR : 1 ≤ R) (he : |en 1 y v 0| ≤ R) :
    ‖monitor (y 0) (v 0)‖ ≤ 18*R+37 := by
  refine monitor_le.mpr ⟨by linarith,he.trans (by linarith),?_⟩
  by_cases h : 1 ≤ ‖y 0‖
  · have hh := not_le.mp fun u => hf ⟨h,u⟩
    have hv : ‖v 0‖^2 ≤ 2*R+4 := by
      rw [Orbit.energy_exact 1 y v 0]
      have hi := inv_anti₀ one_pos h
      rw [inv_one] at hi
      linarith [(abs_le.mp he).2]
    have hr : ‖y 0‖ ≤ 3*‖v 0‖ := by
      linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (v 0))]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hr 2]
  · nlinarith [norm_nonneg (y 0)]

variable (o : Orbit T 1 H y v 0 F)
include o

lemma moderate_monitor (ht : T ≤ 1) (hf : ¬Far T y v) (he : |en 1 y v 0| ≤ base T H)
    (hv : t ∈ Icc 0 T) : ‖monitor (y t) (v t)‖ ≤ moderate T H := by
  have hh := o.strength
  have hb := base_large T hh
  have hd := fun u (hu : u ∈ Icc 0 T) => o.dmonitor hu
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f:=fun u => monitor (y u) (v u)) (f':=fun u => (0,⟪v u,F u⟫,2*⟪y u,v u⟫))
    (K:=3*(H+2)) (ε:=0) (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => right_derivative (v:=fun s => (0,⟪v s,F s⟫,2*⟪y s,v s⟫))
      (hd u (Ico_subset_Icc_self hu)) hu) (initial_monitor ht hf hb he)
    (fun u hu => by rw [add_zero]; exact o.monitor_deriv_bound (Ico_subset_Icc_self hu)) t hv
  rw [gronwallBound_ε0,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (by positivity) (hv.2.trans ht))) (by linarith))

theorem regime (hT : T ≤ 1) (h : ¬escapes T y v) :
    Regime T H (frequency (en 1 y v 0)) (bound T H) y v F := by
  let q := frequency (en 1 y v 0)
  have hq : 1 ≤ q := freq_one _
  have he : q^2 = max 1 (-en 1 y v 0) := freq_sq _
  have hp := o.strength
  have hb := bound_large T hp
  have hl : 1 ≤ bound T H := by linarith
  have hu : H ≤ bound T H := by linarith
  by_cases hq' : 8*(H+1) ≤ q^2
  · have he' : en 1 y v 0 = -q^2 := by
      rw [he]
      have hm : 1 ≤ -en 1 y v 0 := by
        by_contra! hn
        rw [max_eq_left hn.le] at he
        linarith
      rw [max_eq_right hm,neg_neg]
    exact ⟨o,hT,hq,hl,hu,
      fun _ ht => (negative_energy o hT hq he' hq' ht).2.trans (by linarith),
      fun _ ht => (negative_energy o hT hq he' hq' ht).1.trans (by linarith)⟩
  obtain ⟨hf,he'⟩ := not_or.mp h
  have hR : 1 ≤ base T H := base_large T hp
  have h1 : q^2 ≤ base T H := by
    unfold base largeEnergy
    linarith [sq_nonneg (largeSpeed T)]
  have h2 : q ≤ base T H := by nlinarith
  have h3 : |en 1 y v 0| ≤ base T H := by
    refine abs_le.mpr ⟨by linarith [le_max_right (1:ℝ) (-en 1 y v 0)],?_⟩
    unfold base
    linarith
  have hm (t) (ht : t ∈ Icc 0 T) := monitor_le.mp (moderate_monitor o hT hf h3 ht)
  have hd : base T H*(moderate T H+base T H) ≤ bound T H :=
    le_add_of_nonneg_left (by positivity)
  refine ⟨o,hT,hq,hl,hu,?_,?_⟩
  · intro u hu'
    obtain ⟨h₁,_,h₃⟩ := hm u hu'
    have hy : ‖y u‖ ≤ moderate T H+base T H := by nlinarith
    exact (mul_le_mul h1 hy (norm_nonneg _) (by linarith)).trans hd
  · intro u hu'
    have h₁ : |en 1 y v u| ≤ moderate T H := (hm u hu').2.1
    have hh : |en 1 y v u + q^2| ≤ moderate T H + base T H :=
      (abs_add_le _ _).trans (add_le_add h₁ (by rwa [abs_of_nonneg (sq_nonneg _)]))
    exact (mul_le_mul h2 hh (abs_nonneg _) (by linarith)).trans hd

end
end NewtonI.Kepler
