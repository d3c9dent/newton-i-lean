import NewtonI.Tube.Exit
import NewtonI.Moment.Integral

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Early
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {t u s τ ε r : ℝ}
  {X V g F : ℝ → E} {w : ℝ → ℝ}

lemma right {z z' : ℝ → E}
    (hz : ∀ v ∈ Icc 0 t, HasDerivWithinAt z (z' v) (Icc 0 t) v)
    (v : ℝ) (hv : v ∈ Ico 0 t) :
    HasDerivWithinAt z (z' v) (Ici v) v :=
  (hz v (Ico_subset_Icc_self hv)).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds hv.2))) (fun _ hh => ⟨hv.1.trans hh.1,hh.2⟩))

lemma integrate_norm (ht : 0 ≤ t)
    (hx : ∀ u ∈ Icc 0 t, HasDerivWithinAt X (V u) (Icc 0 t) u) (h0 : X 0 = 0)
    (hw : ContinuousOn w (Icc 0 t)) (le : ∀ u ∈ Icc 0 t, ‖V u‖ ≤ w u) :
    ‖X t‖ ≤ ∫ u in (0:ℝ)..t, w u := by
  have hp (v) (hv : v ∈ Icc 0 t) :
      HasDerivWithinAt (fun x => ∫ u in (0:ℝ)..x, w u) (w v) (Icc 0 t) v := by
    have : Fact (v ∈ Icc 0 t) := ⟨hv⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hw.mono (Icc_subset_Icc_right hv.2)).intervalIntegrable_of_Icc hv.1)
      (hw.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc v) (hw v hv)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun v hv => (hx v hv).continuousWithinAt) (right hx) (by simp [h0])
    (fun v hv => (hp v hv).continuousWithinAt) (right hp)
    (fun v hv => le v (Ico_subset_Icc_self hv)) (x:=t) ⟨ht,le_rfl⟩

/-- Use the derivative of X(u) + (t-u)V(u). The primitive error in
velocity is charged in L-infinity and only the first moment of the
force coefficient enters the exponential. -/
lemma cone (ht : t ∈ Icc 0 τ) (h1 : τ ≤ 1) (he : 0 ≤ ε)
    (x0 : X 0 = 0) (v0 : V 0 = 0)
    (x : ∀ u ∈ Icc 0 t, HasDerivWithinAt X (V u + g u) (Icc 0 t) u)
    (v : ∀ u ∈ Icc 0 t, HasDerivWithinAt V (F u) (Icc 0 t) u)
    (err : ∀ u ∈ Icc 0 t, ‖g u‖ ≤ ε)
    (hw : ContinuousOn w (Icc 0 t))
    (bound : ∀ u ∈ Icc 0 t, (τ-u)*‖F u‖ ≤ w u * ‖X u‖) :
    ‖X t‖ ≤ ε + ∫ u in (0:ℝ)..t, w u * ‖X u‖ := by
  have cx : ContinuousOn X (Icc 0 t) := fun u hu => (x u hu).continuousWithinAt
  have der (u) (hu : u ∈ Icc 0 t) :
      HasDerivWithinAt (fun z => X z + (t-z) • V z) (g u + (t-u) • F u) (Icc 0 t) u := by
    have dt : HasDerivWithinAt (fun z => t-z) (-1) (Icc 0 t) u :=
      ((hasDerivAt_id' u).const_sub t).hasDerivWithinAt
    exact ((x u hu).add (dt.smul (v u hu))).congr_deriv (by simp; abel)
  have q := integrate_norm (w:=fun u => ε + w u * ‖X u‖) ht.1 der (by simp [x0,v0])
    (continuousOn_const (c:=ε) |>.add (hw.mul cx.norm)) (by
      intro u hu
      apply (norm_add_le _ _).trans
      apply add_le_add (err _ hu)
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 u) (norm_nonneg _)).trans
        (bound u hu))
  have g : IntervalIntegrable (fun u => w u * ‖X u‖) volume 0 t := (hw.mul cx.norm).intervalIntegrable_of_Icc ht.1
  rw [sub_self,zero_smul,add_zero,intervalIntegral.integral_add intervalIntegrable_const g,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero] at q
  exact q.trans (add_le_add (mul_le_of_le_one_left he (ht.2.trans h1)) le_rfl)
end
end NewtonI.Early

