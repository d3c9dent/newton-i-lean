import NewtonI.Coordinates.Incident
import NewtonI.Moment.Reflection

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open NewtonI.Moment
open scoped Interval
variable {s t u Y C : ℝ} {X W F : ℝ → R3} {k : ℝ → ℝ}

def TwoLoads (k : ℝ → ℝ) (a s C : ℝ) : Prop :=
  ∀ l h : ℝ, l ≤ h → Icc l h ⊆ Icc 0 a →
    ∃ L H : Load l h, (∀ v ∈ Icc l h, 2 * k v ≤ L.f v + H.f v) ∧
      3 * ((1 + L.M s)*(1 + H.M s)) * Real.exp (2*(2+L.M L.c+H.M H.c)) ≤ C

lemma two_velocity (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a)
    (ctrl : TwoLoads k a s C) (b : 0 ≤ Y)
    (i : IntegrableOn W (Icc 0 a)) (j : IntegrableOn F (Icc 0 a))
    (wx : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a, X v - X u = ∫ r in u..v, W r)
    (zero : X s = 0)
    (force : ∀ v ∈ Icc 0 a, ‖F v‖ ≤ 2*k v * ‖X v‖)
    (rest : ∀ v ∈ uIcc s t, ‖W v - ∫ r in s..v, F r‖ ≤ Y) : ‖W t‖ ≤ C * Y := by
  have con : ContinuousOn (fun u => ‖X u‖) (Icc 0 a) := by
    have p : Prim a X W := ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (hs.1.trans hs.2)).mpr i,
      wx _ ⟨le_rfl,hs.1.trans hs.2⟩⟩
    exact p.cont.norm
  have speed (v) (h : v ∈ uIcc s t) : ‖W v‖ ≤ Y + ‖∫ r in s..v, F r‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add (rest _ h) le_rfl)
  have disp (v) (h : v ∈ Icc 0 a) : ‖X v‖ = ‖∫ r in s..v, W r‖ := by
    rw [← wx _ hs _ h,zero,sub_zero]
  have sub := uIcc_subset_Icc hs ht
  rcases le_total s t with w|w
  · rw [uIcc_of_le w] at sub speed
    obtain ⟨L,H,bnd,price⟩ := ctrl s t w sub
    have d : Moment.Motion L H Y (fun u => ‖X u‖) (fun u => ‖W u‖) (fun u => ‖F u‖) := by
      refine ⟨b,((intervalIntegrable_iff_integrableOn_Icc_of_le w).mpr (j.mono_set sub)).norm,((intervalIntegrable_iff_integrableOn_Icc_of_le w).mpr (i.mono_set sub)).norm,
        con.mono sub, fun _ _ => norm_nonneg _,fun _ _ => norm_nonneg _,?_,?_,?_⟩
      · exact fun _ hv => (force _ (sub hv)).trans (mul_le_mul_of_nonneg_right (bnd _ hv) (norm_nonneg _))
      · exact fun _ hv => (disp _ (sub hv)).le.trans (intervalIntegral.norm_integral_le_integral_norm hv.1)
      exact fun _ hv => (speed _ hv).trans
        (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hv.1))
    have z := d.estimate (show t ∈ Icc s t from ⟨w,le_rfl⟩)
    have pos : 0 ≤ ∫ u in s..t, ‖F u‖ := intervalIntegral.integral_nonneg w fun _ _ => norm_nonneg _
    refine ((le_add_of_nonneg_right pos).trans z).trans ?_
    rw [mul_right_comm _ Y]
    exact mul_le_mul_of_nonneg_right price b
  rw [uIcc_of_ge w] at sub speed
  obtain ⟨L,H,bnd,price⟩ := ctrl t s w sub
  have d : Moment.Motion L.reverse H.reverse Y (fun u => ‖X (reflect t s u)‖)
      (fun u => ‖W (reflect t s u)‖) (fun u => ‖F (reflect t s u)‖) := by
    refine ⟨b,reflect_int ((intervalIntegrable_iff_integrableOn_Icc_of_le w).mpr (j.mono_set sub)).norm,
      reflect_int ((intervalIntegrable_iff_integrableOn_Icc_of_le w).mpr (i.mono_set sub)).norm,
      (con.mono sub).comp (show ContinuousOn (reflect t s) (Icc t s) by unfold reflect; fun_prop)
        (fun _ => Moment.back),fun _ _ => norm_nonneg _,fun _ _ => norm_nonneg _,?_,?_,?_⟩
    · exact fun _ hv => (force _ (sub (Moment.back hv))).trans
        (mul_le_mul_of_nonneg_right (bnd _ (Moment.back hv)) (norm_nonneg _))
    · intro u hu
      rw [disp _ (sub (Moment.back hu)),intervalIntegral.integral_symm,norm_neg,
        reflect_eq (fun r => ‖W r‖) t s u]
      exact intervalIntegral.norm_integral_le_integral_norm (Moment.back hu).2
    intro u hu
    apply (speed _ (Moment.back hu)).trans
    rw [intervalIntegral.integral_symm,norm_neg,reflect_eq (fun r => ‖F r‖) t s u]
    exact add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm (Moment.back hu).2)
  have z := d.estimate (show s ∈ Icc t s from ⟨w,le_rfl⟩)
  rw [reflect_eq (fun u => ‖F u‖) t s s,
    show reflect t s s = t by unfold reflect; ring,Load.loss,Load.P,Load.size,Load.size,
    L.reverse_initial,H.reverse_initial,L.reverse_c,H.reverse_c] at z
  have pos : 0 ≤ ∫ u in t..s, ‖F u‖ := intervalIntegral.integral_nonneg w fun _ _ => norm_nonneg _
  refine ((le_add_of_nonneg_right pos).trans z).trans ?_
  rw [mul_right_comm _ Y]
  exact mul_le_mul_of_nonneg_right price b

theorem two_position (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a)
    (ctrl : TwoLoads k a s C) (b : 0 ≤ Y)
    (i : IntegrableOn W (Icc 0 a)) (j : IntegrableOn F (Icc 0 a))
    (wx : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a, X v - X u = ∫ r in u..v, W r)
    (zero : X s = 0)
    (force : ∀ v ∈ Icc 0 a, ‖F v‖ ≤ 2*k v * ‖X v‖)
    (rest : ∀ v, v = s ∨ between s t v → ‖W v - ∫ r in s..v, F r‖ ≤ Y) :
    ‖X t‖ ≤ C * Y * |t-s| := by
  refine arc_position (wx _ hs _ ht) zero ?_
  intro v hv ne
  exact two_velocity hs (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hv))
    ctrl b i j wx zero force (fun _ h => rest _ (nearer hv ne h))
end
end NewtonI.Coordinates
