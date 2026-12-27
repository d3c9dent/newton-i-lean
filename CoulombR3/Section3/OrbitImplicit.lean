import CoulombR3.Section3.OrbitSmooth
import CoulombR3.Section3.OrbitVolterra
open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal
namespace CoulombR3.Section3.Orbit
open Section1 Section2 Section2.Particles Diagonal
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} [TopologicalSpace I] [CompactSpace I]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]


variable [CompleteSpace E] {a : ℝ}

/-- Solving the nonlinear problem on a compact interval uses the inverse
function theorem for the entire path. The time endpoint is held fixed. -/
theorem recover {s : Set E} {f : E → E} {x : F} {u : F → E} {p : Set F}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hi : InjOn f s)
    (hp : p ∈ 𝓝 x) (hu : MapsTo u p s) {y : F → E} (hy : ContDiffAt ℝ ∞ y x)
    (eq : EqOn (f ∘ u) y p) {D : E ≃L[ℝ] E} (hd : HasFDerivAt f (D : E →L[ℝ] E) (u x)) :
    ContDiffAt ℝ ∞ u x ∧
    HasFDerivAt u (D.symm.toContinuousLinearMap.comp (fderiv ℝ y x)) x := by
  have a := hu (mem_of_mem_nhds hp)
  have c := hf.contDiffAt (hs.mem_nhds a)
  have z : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have d := c.hasStrictFDerivAt hd z
  let v := d.localInverse f D (u x)
  have e : f (u x) = y x := eq (mem_of_mem_nhds hp)
  have cv : ContDiffAt ℝ ∞ v (y x) := by rw [← e]; exact c.to_localInverse hd z
  have dv : HasFDerivAt v D.symm.toContinuousLinearMap (y x) := by
    rw [← e]; exact d.to_localInverse.hasFDerivAt
  have r : v (y x) ∈ s := by rw [← e]; unfold v; rw [d.localInverse_apply_image]; exact a
  have back : ∀ᶠ b in 𝓝 (y x), f (v b) = b := by rw [← e]; exact d.eventually_right_inverse
  have same : u =ᶠ[𝓝 x] v ∘ y := by
    filter_upwards [hp, (cv.continuousAt.comp hy.continuousAt) (hs.mem_nhds r),
      hy.continuousAt.eventually back] with w hw hv ew
    exact hi (hu hw) hv ((eq hw).trans ew.symm)
  exact ⟨(cv.comp x hy).congr_of_eventuallyEq same,
    (dv.comp x (hy.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq same⟩

def defect (ha : 0 ≤ a) (f : E → E) (u : Path a E) := u - volumePrim ha (act f u)

variable {s : Set E} {f : E → E}
omit [CompleteSpace E] in
theorem defect_smooth (ha : 0 ≤ a) (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (defect ha f) (tube (Seg a) s) := by
  have l := smooth_act (I:=Seg a) hs hf
  have q : ContDiff ℝ ∞ (volumePrim (E:=E) ha) :=
    ContinuousLinearMap.contDiff (E:=Path a E) (F:=Path a E) _
  exact contDiffOn_id.sub (q.comp_contDiffOn l)

theorem defect_deriv (ha : 0 ≤ a) (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {u : Path a E}
    (hu : u ∈ tube (Seg a) s) :
    HasFDerivAt (defect ha f) (inverse ha (act (fderiv ℝ f) u)).toContinuousLinearMap u := by
  have a₀ := act_derivative hs hf hu
  have e : HasFDerivAt (volumePrim ha) (volumePrim ha) (act f u) :=
    ContinuousLinearMap.hasFDerivAt (E:=Path a E) (F:=Path a E) _
  exact (hasFDerivAt_id _).sub (e.comp _ a₀)

end
end CoulombR3.Section3.Orbit
