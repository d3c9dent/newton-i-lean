import CoulombR3.Section3.OrbitPaths
open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal
namespace CoulombR3.Section3.Orbit
open Section1 Section2 Section2.Particles Diagonal
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} [TopologicalSpace I] [CompactSpace I]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]


variable {s : Set E} {f : E → F}

theorem act_derivative (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : C(I,E)}
    (hx : x ∈ tube I s) :
    HasFDerivAt (act f) (app (act (fderiv ℝ f) x)) x := by
  have df := (contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hf
  have op := open_tube (I:=I) hs
  have dc := (continuous_act (I:=I) df.2.continuousOn).continuousAt (op.mem_nhds hx)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,b⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds hx)
    (dc (Metric.ball_mem_nhds _ hε)))
  have localest (t : I) (v : E) (hv : v ∈ Metric.ball (x t) δ) :
      v ∈ s ∧ ‖fderiv ℝ f v - fderiv ℝ f (x t)‖ ≤ ε := by
    let u := x + const I (v - x t)
    have h : u ∈ Metric.ball x δ := by
      rw [Metric.mem_ball,dist_eq_norm,show u-x=const I (v-x t) by unfold u; abel]
      exact ((ContinuousMap.norm_le _ (norm_nonneg (v - x t))).mpr
        (fun _ => le_rfl)).trans_lt (by simpa [Metric.mem_ball,dist_eq_norm] using hv)
    have eq : u t = v := by simp [u]
    obtain ⟨m,c⟩ := b h
    refine ⟨eq ▸ m (mem_univ t),?_⟩
    change dist (act (fderiv ℝ f) u) (act (fderiv ℝ f) x) < ε at c
    rw [dist_eq_norm] at c
    have l := (ContinuousMap.norm_coe_le_norm _ t).trans c.le
    simpa only [sub_apply,act_apply df.2.continuousOn m,
      act_apply df.2.continuousOn hx,eq] using l
  filter_upwards [Metric.ball_mem_nhds (0 : C(I,E)) hδ] with y hy
  have c : x+y ∈ Metric.ball x δ := by simpa [Metric.mem_ball] using hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg y))).mpr
  intro t
  simp only [sub_apply,act_apply hf.continuousOn (b c).1,act_apply hf.continuousOn hx,
    app_at,act_apply df.2.continuousOn hx]
  have yc : (x+y) t ∈ Metric.ball (x t) δ :=
    (ContinuousMap.dist_apply_le_dist t).trans_lt (show dist (x+y) x < δ from c)
  have z := (convex_ball (x t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f:=f) (f':=fderiv ℝ f)
    (fun r hr => ((df.1.differentiableAt (hs.mem_nhds
      (localest t r hr).1)).hasFDerivAt).hasFDerivWithinAt)
    (fun r hr => (localest t r hr).2) (Metric.mem_ball_self hδ) yc
  simpa using z.trans (mul_le_mul_of_nonneg_left
    (show ‖(x+y) t - x t‖ ≤ ‖y‖ by simpa using y.norm_coe_le_norm t) hε.le)

theorem smooth_act (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (act f) (tube I s) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero => simpa using continuous_act (I:=I) hf.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (open_tube hs)]
    refine ⟨fun x hx => (act_derivative hs hf hx).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have id := ih (((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hf).2)
    have cs : ContDiff ℝ n (fun B : C(I, E →L[ℝ] F) => app B) := by
      exact ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=C(I,E →L[ℝ] F))
        (F:=C(I,E) →L[ℝ] C(I,F)) (app (I:=I) (E:=E) (F:=F))
    exact (cs.comp_contDiffOn id).congr fun x hx => (act_derivative hs hf hx).fderiv

end
end CoulombR3.Section3.Orbit
