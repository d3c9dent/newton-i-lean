import NewtonI.Pair.WorkGain

/-! Newton-I, first part of l:binaryvolume. On any positive-radius
prefix, the rescaled orbital energy and radius are controlled without
an a priori speed bound or a sign restriction on the energy. -/
open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Pair
noncomputable section
set_option maxHeartbeats 800000

def monitor (y u : R3) : ℝ × ℝ × ℝ := (1, energy 1 y u, ‖y‖^2)
lemma monitor_le {M : ℝ} {y u : R3} :
    ‖monitor y u‖ ≤ M ↔ 1 ≤ M ∧ |energy 1 y u| ≤ M ∧ ‖y‖^2 ≤ M := by
  simp [monitor,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
lemma monitor_bounds (y u : R3) :
    1 ≤ ‖monitor y u‖ ∧ |energy 1 y u| ≤ ‖monitor y u‖ ∧ ‖y‖^2 ≤ ‖monitor y u‖ :=
  monitor_le.mp le_rfl

def InitialBound (b : ℝ) (y u : R3) :=
  ‖y‖ + ‖u‖ + Real.sqrt (‖y‖⁻¹) ≤ b

lemma initial_parts {b : ℝ} {y u : R3} (h : InitialBound b y u) :
    ‖y‖ ≤ b ∧ ‖u‖ ≤ b ∧ ‖y‖⁻¹ ≤ b^2 := by
  unfold InitialBound at h
  have hi := norm_nonneg y
  have hj := norm_nonneg u
  have hk := Real.sqrt_nonneg (‖y‖⁻¹)
  have hf : Real.sqrt (‖y‖⁻¹) ≤ b := by linarith
  have hp := pow_le_pow_left₀ hk hf 2
  rw [Real.sq_sqrt (by positivity)] at hp
  exact ⟨by linarith,by linarith,hp⟩

lemma monitor_initial {b : ℝ} {y u : R3} (hb : 1 ≤ b) (h : InitialBound b y u) :
    ‖monitor y u‖ ≤ 3*b^2 := by
  obtain ⟨h1,h2,h3⟩ := initial_parts h
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h6 : 0 ≤ ‖y‖⁻¹ := by positivity
  rw [monitor_le,energy,abs_le]
  refine ⟨by nlinarith,⟨by linarith [sq_nonneg ‖u‖],by linarith [sq_nonneg b]⟩,by
    linarith [sq_nonneg b]⟩

lemma monitor_radial {y u : R3} (hr : 0 < ‖y‖) :
    ‖y‖*‖u‖ ≤ 3*‖monitor y u‖ := by
  let A := ‖monitor y u‖
  obtain ⟨h1,h2,h3⟩ := monitor_bounds y u
  have he : (‖y‖*‖u‖)^2 = 2*energy 1 y u*‖y‖^2 + 4*‖y‖ := by
    unfold energy
    field_simp
    ring
  have h4 : ‖y‖ ≤ A := le_of_sq_le_sq (h3.trans (by unfold A; nlinarith)) (norm_nonneg _)
  have h5 : energy 1 y u * ‖y‖^2 ≤ A*A := mul_le_mul (abs_le.mp h2).2 h3
    (sq_nonneg _) (norm_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  change 1 ≤ A at h1
  change _ ≤ (3*A)^2
  nlinarith

def energyC (H : ℝ) := 3 * Real.exp (3*(H+2))
lemma energyC_pos (H : ℝ) : 0 < energyC H := by unfold energyC; positivity

namespace Orbit
variable {s H b t : ℝ} {y u F : ℝ → R3} (o : Orbit s 1 H y u 0 F)
include o

lemma dmonitor (ht : t ∈ Icc 0 s) :
    HasDerivWithinAt (fun v => monitor (y v) (u v)) (0,⟪u t,F t⟫,2*⟪y t,u t⟫) (Icc 0 s) t := by
  have hy : HasDerivWithinAt y (u t) (Icc 0 s) t := by simpa using o.dy t ht
  exact (hasDerivWithinAt_const t (Icc 0 s) (1:ℝ)).prodMk
    ((energy_deriv hy (o.du t ht) (o.pos _ ht)).prodMk hy.norm_sq)

lemma monitor_deriv_bound (ht : t ∈ Icc 0 s) :
    ‖((0:ℝ),⟪u t,F t⟫,2*⟪y t,u t⟫)‖ ≤ 3*(H+2)*‖monitor (y t) (u t)‖ := by
  have h := monitor_radial (u:=u t) (o.pos t ht)
  have hn := o.strength
  have hp := norm_nonneg (monitor (y t) (u t))
  rw [Prod.norm_def,Prod.norm_def,norm_zero]
  refine max_le (by positivity) (max_le ?_ ?_)
  · apply (norm_inner_le_norm _ _).trans
    apply (mul_le_mul_of_nonneg_left (o.bound _ ht) (norm_nonneg _)).trans
    linarith [mul_le_mul_of_nonneg_left h hn]
  · rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    linarith [mul_nonneg hn hp]

theorem monitor_bound (hs : s ≤ 1) (hb : 1 ≤ b) (h0 : InitialBound b (y 0) (u 0))
    (ht : t ∈ Icc 0 s) : ‖monitor (y t) (u t)‖ ≤ energyC H*b^2 := by
  have hd := fun v (hv : v ∈ Icc 0 s) => o.dmonitor hv
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f:=fun v => monitor (y v) (u v)) (f':=fun v => (0,⟪u v,F v⟫,2*⟪y v,u v⟫))
    (K:=3*(H+2)) (ε:=0)
    (fun v hv => (hd v hv).continuousWithinAt)
    (fun v hv => (hd v (Ico_subset_Icc_self hv)).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (Iic_mem_nhds hv.2))) (fun _ hh => ⟨hv.1.trans hh.1,hh.2⟩)))
    (monitor_initial hb h0) (fun v hv => by
      rw [add_zero]
      exact o.monitor_deriv_bound (Ico_subset_Icc_self hv)) t ht
  rw [gronwallBound_ε0,sub_zero] at h
  apply h.trans
  unfold energyC
  rw [mul_right_comm 3]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (by have := o.strength; positivity) (ht.2.trans hs)))
    (by norm_num)) (sq_nonneg _)

theorem energy_radius (hs : s ≤ 1) (hb : 1 ≤ b) (h0 : InitialBound b (y 0) (u 0))
    (ht : t ∈ Icc 0 s) : |en 1 y u t| + ‖y t‖^2 ≤ 2*energyC H*b^2 := by
  obtain ⟨_,h1,h2⟩ := monitor_le.mp (o.monitor_bound hs hb h0 ht)
  unfold en
  linarith

end Orbit
end
end NewtonI.Pair
