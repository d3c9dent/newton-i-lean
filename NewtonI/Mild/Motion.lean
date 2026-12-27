import NewtonI.Mild.Unique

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

variable {v w g : ℝ → E}

/-- An integral solution with zero position and velocity at time zero.
The velocity can be driven by a merely integrable acceleration. -/
structure Motion (T : ℝ) (x v f : ℝ → E) : Prop where
  cx : ContinuousOn x (Icc 0 T)
  cv : ContinuousOn v (Icc 0 T)
  acc : IntegrableOn f (Icc 0 T)
  pos : ∀ t ∈ Icc 0 T, x t = ∫ u in Icc (0:ℝ) t, v u
  vel : ∀ t ∈ Icc 0 T, v t = ∫ u in Icc (0:ℝ) t, f u

namespace Motion
variable (h : Motion T x v f)
include h

omit [CompleteSpace E] in
lemma congr (he : EqOn f g (Icc 0 T)) : Motion T x v g := by
  refine ⟨h.cx,h.cv,h.acc.congr_fun he measurableSet_Icc,h.pos,?_⟩
  intro t ht
  exact (h.vel t ht).trans (setIntegral_congr_fun measurableSet_Icc
    (he.mono (Icc_subset_Icc_right ht.2)))

lemma project (L : E →L[ℝ] F) :
    Motion T (fun u => L (x u)) (fun u => L (v u)) (fun u => L (f u)) := by
  refine ⟨L.continuous.comp_continuousOn h.cx,L.continuous.comp_continuousOn h.cv,
    L.integrable_comp h.acc,?_,?_⟩
  · intro t ht
    rw [h.pos t ht]
    exact (L.integral_comp_comm ((h.cv.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc)).symm
  intro t ht
  rw [h.vel t ht]
  exact (L.integral_comp_comm (h.acc.mono_set (Icc_subset_Icc_right ht.2))).symm

omit [CompleteSpace E] in
lemma add (p : Motion T y w g) : Motion T (x+y) (v+w) (f+g) := by
  refine ⟨h.cx.add p.cx,h.cv.add p.cv,h.acc.add p.acc,?_,?_⟩
  · intro t ht
    have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    simp only [Pi.add_apply,h.pos t ht,p.pos t ht]
    exact (integral_add (h.cv.mono hi).integrableOn_Icc (p.cv.mono hi).integrableOn_Icc).symm
  intro t ht
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  simp only [Pi.add_apply,h.vel t ht,p.vel t ht]
  exact (integral_add (h.acc.mono_set hi) (p.acc.mono_set hi)).symm

lemma position (ht : t ∈ Icc 0 T) :
    x t = ∫ u in Icc (0:ℝ) t, (t-u) • f u := by
  rw [h.pos t ht,← twice (h.acc.mono_set (Icc_subset_Icc_right ht.2))]
  exact setIntegral_congr_fun measurableSet_Icc
    (fun u hu => h.vel u ⟨hu.1,hu.2.trans ht.2⟩)

lemma deriv (ht : t ∈ Icc 0 T) : HasDerivWithinAt x (v t) (Icc 0 T) t :=
  (primitive_deriv h.cv ht).congr h.pos (h.pos t ht)

omit [CompleteSpace E] in
lemma zero (hT : 0 ≤ T) : x 0 = 0 ∧ v 0 = 0 := by
  rw [h.pos 0 (left_mem_Icc.mpr hT),h.vel 0 (left_mem_Icc.mpr hT)]
  simp

end Motion

end
end NewtonI.Linear
