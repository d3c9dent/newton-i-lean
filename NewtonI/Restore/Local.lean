import NewtonI.Restore.Impacts

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}


variable {e : Edge A.n} {C v D : ℝ}

lemma sec_le (ht : t ∈ P.commonSet Q) :
    ‖Slow.sec P Q e t‖ ≤ 2*P.kernel Q e e t * ‖Slow.x P Q e t‖ := by
  rw [Slow.secant P Q e ht,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (kick_cost P Q e ht) (by norm_num)

lemma field_le (w : Bounded P Q e Y) (ht : t ∈ P.commonSet Q) :
    ‖Slow.field P Q e t‖ ≤ 2*A.H*Y := by
  have a := P.P.full (P.common_left Q ht)
  have g (i : Fin A.n) (l : phase P Q i t ≤ Y) :
      ‖P.P.E i t-Q.P.E i t‖ ≤ A.H*Y :=
    (Tube.field_lip A.field a _ _).trans (mul_le_mul_of_nonneg_left (x_test ht l) A.field.nn)
  rw [Slow.field,Prefix.F,Prefix.F,sub_sub_sub_comm,mul_assoc,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (g _ (w _ ht).1) (g _ (w _ ht).2))

lemma based (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q)
    (z : Slow.w P Q e s = 0) :
    Slow.w P Q e t - (∫ u in s..t, Slow.sec P Q e u) =
      Slow.err P Q e s t + ∫ u in s..t, Slow.field P Q e u := by
  have a := uIcc_subset_Icc hs ht
  have hx := Linear.segment_ftc
    (x:=fun r => Slow.w P Q e r - Slow.err P Q e s r)
    (g:=fun r => Slow.sec P Q e r + Slow.field P Q e r)
    (fun r hr => (Slow.dw P Q e s (a hr)).mono a)
    (((Slow.csec P Q e).add (Slow.cfield P Q e)).mono a)
  rw [show Slow.err P Q e s s = 0 by simp [Slow.err],z,sub_zero,sub_zero,
    intervalIntegral.integral_add ((Slow.csec P Q e).mono a).intervalIntegrable
      ((Slow.cfield P Q e).mono a).intervalIntegrable] at hx
  rw [show Slow.w P Q e t = ((∫ u in s..t, Slow.sec P Q e u)+
    ∫ u in s..t, Slow.field P Q e u) + Slow.err P Q e s t by rw [hx]; abel]
  abel

def nearCost (H r Y v : ℝ) := 4*r+2*H*Y*v

lemma near_pos (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q)
    (h : Bounded P Q e Y) (z : Slow.phase P Q e s = 0)
    (a : Partial P Q e.l e.r r) (b : Partial P Q e.r e.l r) (hr : 0 ≤ r)
    (ctrl : Coordinates.TwoLoads (P.kernel Q e e) (P.commonTime Q) s C)
    (l : |t-s| ≤ v) :
    ‖Slow.x P Q e t‖ ≤ C * nearCost A.H r Y v * |t-s| := by
  have vy := h.nn
  have nn := A.field.nn
  have hv := (abs_nonneg _).trans l
  obtain ⟨z₁,z₂⟩ := rel_zero z
  refine displacement hs ht z₁ ?_
  intro u hu
  refine Coordinates.two_velocity hs (uIcc_subset_Icc hs ht hu) ctrl
    (by unfold nearCost; positivity)
    (Slow.cw P Q e).integrableOn_Icc (Slow.csec P Q e).integrableOn_Icc
    (fun _ hx _ hy => x_move P Q e hx hy) z₁ (fun _ hx => sec_le hx) ?_
  intro w hw
  have j := uIcc_subset_uIcc_left hu hw
  have hw' := uIcc_subset_Icc hs ht j
  rw [based hs hw' z₂]
  have k : |w-s| ≤ v := by
    apply le_trans _ l
    rcases le_total s t with m|m
    · rw [uIcc_of_le m] at j
      rw [abs_of_nonneg (sub_nonneg.mpr j.1),abs_of_nonneg (sub_nonneg.mpr m)]
      linarith [j.2]
    rw [uIcc_of_ge m] at j
    rw [abs_of_nonpos (sub_nonpos.mpr j.2),abs_of_nonpos (sub_nonpos.mpr m)]
    linarith [j.1]
  apply (norm_add_le _ _).trans
  refine add_le_add (partial_osc a b hs hw') ?_
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun _ hj => field_le h (uIcc_subset_Icc hs hw' (uIoc_subset_uIcc hj)))).trans
      (mul_le_mul_of_nonneg_left k (by positivity))

end
end NewtonI.Restore
