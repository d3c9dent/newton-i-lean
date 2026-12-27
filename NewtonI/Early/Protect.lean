import NewtonI.Early.Fence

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

theorem protect (ht : 0 ≤ τ) (h1 : τ ≤ 1) (he : 0 ≤ ε)
    (x0 : X 0 = 0) (v0 : V 0 = 0)
    (x : ∀ u ∈ Icc 0 τ, HasDerivWithinAt X (V u + g u) (Icc 0 τ) u)
    (v : ∀ u ∈ Icc 0 τ, ‖X u‖ ≤ r → HasDerivWithinAt V (F u) (Icc 0 τ) u)
    (err : ∀ u ∈ Icc 0 τ, ‖g u‖ ≤ ε)
    (hw : ContinuousOn w (Icc 0 τ)) (nw : ∀ u ∈ Icc 0 τ, 0 ≤ w u)
    (bound : ∀ u ∈ Icc 0 τ, ‖X u‖ ≤ r → (τ-u)*‖F u‖ ≤ w u * ‖X u‖)
    (low : ε * Real.exp (∫ u in (0:ℝ)..τ, w u) < r) :
    ∀ t ∈ Icc 0 τ, ‖X t‖ ≤ r := by
  have cx : ContinuousOn X (Icc 0 τ) := fun u hu => (x u hu).continuousWithinAt
  have hr : 0 ≤ r := (mul_nonneg he (Real.exp_pos _).le).trans low.le
  have h0 : ‖X 0‖ ≤ r := by rw [x0,norm_zero]; exact hr
  have showall : ∀ t ∈ uIcc 0 τ, ‖X t‖ ≤ ε * Real.exp (∫ u in (0:ℝ)..τ, w u) := by
    apply Tube.prevent_exit (f:=fun z => ‖X z‖) (by rw [uIcc_of_le ht]; exact cx.norm) h0 low
    intro t tt past
    rw [uIcc_of_le ht] at tt
    rw [uIcc_of_le tt.1] at past
    have sub : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc_right tt.2
    have c := hw.mono sub
    have h := integral_gronwall tt.1 he (φ:=fun z => ‖X z‖)
      (c.intervalIntegrable_of_Icc tt.1) (fun z hz => nw z (sub hz))
      ⟨r,hr,past⟩ ((c.mul (cx.mono sub).norm).intervalIntegrable_of_Icc tt.1)
      (fun z hz => cone (F:=F) (sub hz) h1 he x0 v0
        (fun i hi => (x _ (sub (Icc_subset_Icc_right hz.2 hi))).mono
          (Icc_subset_Icc_right (sub hz).2))
        (fun i hi => (v _ (sub (Icc_subset_Icc_right hz.2 hi))
          (past _ (Icc_subset_Icc_right hz.2 hi))).mono (Icc_subset_Icc_right (sub hz).2))
        (fun i hi => err _ (Icc_subset_Icc_right (sub hz).2 hi))
        (hw.mono (Icc_subset_Icc_right (sub hz).2))
        (fun i hi => bound _ (Icc_subset_Icc_right (sub hz).2 hi)
          (past _ (Icc_subset_Icc_right hz.2 hi)))) t ⟨tt.1,le_rfl⟩
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (intervalIntegral.integral_mono_interval le_rfl tt.1 tt.2
        ((ae_restrict_mem measurableSet_Ioc).mono (fun z hz => nw z (Ioc_subset_Icc_self hz)))
        (hw.intervalIntegrable_of_Icc ht))) he)
  rw [uIcc_of_le ht] at showall
  exact fun t ht => (showall t ht).trans low.le
end
end NewtonI.Early
