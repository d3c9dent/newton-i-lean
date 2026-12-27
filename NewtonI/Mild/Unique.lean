import NewtonI.Mild.Drive

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Linear
noncomputable section
set_option maxHeartbeats 950000

set_option synthInstance.maxSize 8192
set_option maxRecDepth 3600
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {T t s : ℝ} {A : ℝ → Endo E} {x y f : ℝ → E}

namespace Mild
variable (hx : Mild T A f x) (hf : IntegrableOn f (Icc 0 T))
include hx

omit [CompleteSpace E] in
lemma split (hA : ContinuousOn A (Icc 0 T)) (hi : IntegrableOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    x t = (∫ u in Icc (0:ℝ) t, A u (x u)) + ∫ u in Icc (0:ℝ) t, f u := by
  have h : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  rw [hx.eqn t ht,integral_add ((hA.clm_apply hx.continuous).mono h).integrableOn_Icc (hi.mono_set h)]

omit [CompleteSpace E] in
lemma start (hT : 0 ≤ T) : x 0 = 0 := by
  rw [hx.eqn 0 (left_mem_Icc.mpr hT)]
  simp

include hf

omit [CompleteSpace E] in
lemma diff (hA : ContinuousOn A (Icc 0 T)) (hy : Mild T A f y) :
    EqOn (x-y) (fun t => ∫ u in Icc (0:ℝ) t, A u ((x-y) u)) (Icc 0 T) := by
  intro t ht
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h₁ := ((hA.clm_apply hx.continuous).mono hi).integrableOn_Icc (μ:=volume)
  have h₂ := ((hA.clm_apply hy.continuous).mono hi).integrableOn_Icc (μ:=volume)
  simp only [Pi.sub_apply,map_sub]
  rw [hx.split hA hf ht,hy.split hA hf ht,add_sub_add_right_eq_sub,integral_sub h₁ h₂]

variable [FiniteDimensional ℝ E]

theorem unique (P : Frame 0 T A) (hy : Mild T A f y) : EqOn x y (Icc 0 T) := by
  have he := hx.diff hf P.cont hy
  have hc := P.cont.clm_apply (hx.continuous.sub hy.continuous)
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt (x-y) (A u ((x-y) u)) (Icc 0 T) u :=
    (primitive_deriv hc hu).congr he (he hu)
  intro t ht
  have h₀ := left_mem_Icc.mpr P.time
  have hi := uIcc_subset_Icc h₀ ht
  have h := P.unique (x:=x-y) h₀ ht (fun u hu => (hd u (hi hu)).mono hi)
  simpa [hx.start P.time,hy.start P.time,sub_eq_zero] using h

theorem representation (P : Frame 0 T A) (ht : t ∈ Icc 0 T) :
    x t = ∫ u in Icc (0:ℝ) t, P.map t u (f u) :=
  (hx.unique hf P (P.mild hf) ht).trans (P.drive_eq hf ht)

end Mild

end
end NewtonI.Linear
