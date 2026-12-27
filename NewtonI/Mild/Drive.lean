import NewtonI.Mild.Primitive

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

/-- Zero initial value, with time-dependent linear term and integrable force. -/
structure Mild (T : ℝ) (A : ℝ → Endo E) (f x : ℝ → E) : Prop where
  continuous : ContinuousOn x (Icc 0 T)
  eqn : ∀ t ∈ Icc 0 T, x t = ∫ u in Icc (0:ℝ) t, A u (x u) + f u

namespace Frame
variable (P : Frame 0 T A)

def drive (f : ℝ → E) (t : ℝ) := P.X t (∫ u in Icc (0:ℝ) t, P.Y u (f u))

omit [CompleteSpace E] in
lemma drive_cont (hf : IntegrableOn f (Icc 0 T)) : ContinuousOn (P.drive f) (Icc 0 T) :=
  P.cx.clm_apply (primitive_cont P.time (apply_int P.cy hf))

lemma drive_eq (hf : IntegrableOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    P.drive f t = ∫ u in Icc (0:ℝ) t, P.map t u (f u) :=
  ((P.X t).integral_comp_comm ((apply_int P.cy hf).mono_set (Icc_subset_Icc_right ht.2))).symm

variable [FiniteDimensional ℝ E]
lemma drive_part (hf : IntegrableOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    (∫ u in Icc (0:ℝ) t, A u (P.drive f u)) = P.drive f t - ∫ v in Icc (0:ℝ) t, f v := by
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hA := (P.cont.clm_comp P.cx).mono hi
  have hF := (apply_int P.cy hf).mono_set hi
  have hr : IntegrableOn (fun v => P.map t v (f v)) (Icc 0 t) :=
    (P.X t).integrable_comp hF
  rw [P.drive_eq hf ht,← integral_sub hr (hf.mono_set hi)]
  refine (triangle hA hF).trans ?_
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  have h := hi hv
  have hc : ContinuousOn (fun u => P.map u v (f v)) (Icc 0 T) :=
    fun _ hh => (P.dmap_apply _ hh _).continuousWithinAt
  have he := first_ftc h ht hv.2 (P.cont.clm_apply hc)
    (fun u hu => P.dmap_apply v hu (f v))
  rw [P.map_start h] at he
  exact he

theorem mild (hf : IntegrableOn f (Icc 0 T)) : Mild T A f (P.drive f) := by
  refine ⟨P.drive_cont hf,?_⟩
  intro t ht
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hx := (P.cont.clm_apply (P.drive_cont hf)).mono hi
  rw [integral_add hx.integrableOn_Icc (hf.mono_set hi),P.drive_part hf ht,sub_add_cancel]

end Frame

end
end NewtonI.Linear
