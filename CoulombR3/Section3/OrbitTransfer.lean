import CoulombR3.Section3.OrbitRun
open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal
namespace CoulombR3.Section3.Orbit
open Section1 Section2 Section2.Particles Diagonal
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} [TopologicalSpace I] [CompactSpace I]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]


variable {n : ℕ} {x y : State n} {a : ℝ}

def solve [CompleteSpace E] (ha : 0 ≤ a) (A : Path a (Op E)) : E →L[ℝ] Path a E :=
  (inverse ha A).symm.toContinuousLinearMap.comp (const (Seg a))

lemma solve_eq [CompleteSpace E] (ha : 0 ≤ a) (A : Path a (Op E)) (x : E) :
    solve ha A x = const (Seg a) x + volumePrim ha (app A (solve ha A x)) := by
  have u : inverse ha A (solve ha A x) = const (Seg a) x :=
    (inverse ha A).apply_symm_apply _
  rw [inverse_val] at u
  exact sub_eq_iff_eq_add.mp u

def coeff (a : ℝ) (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) (hy : y ∈ safe 0) :=
  rel hn (track_mem a hn hx) (track_mem a hn hy)

lemma coeff_val (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) (hy : y ∈ safe 0) (t : Seg a) :
    coeff a hn hx hy t = system (bonds (run x t) (run y t)) := by
  change system (bonds (track a x t) (track a y t)) = _
  rw [track_apply hn hx,track_apply hn hy]

/-- Secants of the actual flow use precisely the same propagator as its derivatives. -/
theorem track_sub (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) (hy : y ∈ safe 0) :
    track a x - track a y = solve ha (coeff a hn hx hy) (x-y) := by
  apply (inverse ha (coeff a hn hx hy)).injective
  have w := defect_sub ha hn (track_mem a hn hx) (track_mem a hn hy)
  rw [track_eq ha hn hx,track_eq ha hn hy,← map_sub] at w
  exact w.symm.trans ((inverse ha (coeff a hn hx hy)).apply_symm_apply _).symm

theorem smooth_track (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) :
    ContDiffAt ℝ ∞ (track a) x ∧ HasFDerivAt (track a) (solve ha (coeff a hn hx hx)) x := by
  let c := const (E:=State n) (Seg a)
  have e : EqOn (defect ha rhs ∘ track a) c (safe 0) := fun _ hy => track_eq ha hn hy
  have d := defect_deriv ha (open_safe 0) rhs_smooth (track_mem a hn hx)
  have cv : ContDiff ℝ ∞ c := ContinuousLinearMap.contDiff (E:=State n)
    (F:=Path a (State n)) c
  have h := recover (open_tube (open_safe 0)) (defect_smooth ha (open_safe 0) rhs_smooth)
    (defect_inj ha hn) ((open_safe 0).mem_nhds hx) (fun _ hy => track_mem a hn hy)
    cv.contDiffAt e d
  have eq : act (fderiv ℝ rhs) (track a x) = coeff a hn hx hx := by
    apply ContinuousMap.ext
    intro t
    rw [act_apply ((contDiffOn_infty_iff_fderiv_of_isOpen
      (open_safe 0)).mp rhs_smooth).2.continuousOn (track_mem a hn hx),
      rhs_jacobian hn (track_mem a hn hx (mem_univ t))]
    rfl
  have de : fderiv ℝ c x = c :=
    (ContinuousLinearMap.hasFDerivAt (E:=State n) (F:=Path a (State n)) c).fderiv
  rw [de,eq] at h
  exact h

def kernel [CompleteSpace E] (ha : 0 ≤ a) (A : Path a (Op E)) (t : Seg a) : Op E :=
  (ContinuousMap.evalCLM ℝ t).comp (solve ha A)

theorem smooth_fixed (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) {t : ℝ} (ht : t ∈ Icc 0 a) :
    ContDiffAt ℝ ∞ (fun z => run z t) x ∧
      HasFDerivAt (fun z => run z t) (kernel ha (coeff a hn hx hx) ⟨t,ht⟩) x := by
  let v := (ContinuousMap.evalCLM ℝ (⟨t,ht⟩ : Seg a) (M:=State n))
  have same : (fun z => run z t) =ᶠ[𝓝 x] v ∘ track a := by
    filter_upwards [(open_safe 0).mem_nhds hx] with y hy
    exact (track_apply hn hy ⟨t,ht⟩).symm
  obtain ⟨c,d⟩ := smooth_track ha hn hx
  have cv : ContDiff ℝ ∞ v := v.contDiff
  exact ⟨(cv.contDiffAt.comp x c).congr_of_eventuallyEq same,
    (v.hasFDerivAt.comp x d).congr_of_eventuallyEq same⟩

end
end CoulombR3.Section3.Orbit
