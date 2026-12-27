import NewtonI.Coordinates.Attraction
/-! Local version of OrbitRun and OrbitTransfer, on the genuine domain
of the gravitational N-body flow. Derivatives are at fixed times. -/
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
variable {n : ℕ} {x y : State n} {a : ℝ}

def track (a : ℝ) (x : State n) : Path a (State n) :=
  if h : x ∈ domain a then
    ⟨_,continuousOn_iff_continuous_domRestrict.mp h.choose_spec.cont⟩ else const _ x

lemma track_apply (hn : 0 < (n:ℝ)) (hx : x ∈ domain a) (t : Seg a) :
    track a x t = evolve t x := by
  rw [track,dite_eq_left hx]
  exact (hx.choose_spec.evolve_eq (by exact_mod_cast hn) t.property).symm

lemma track_mem (a : ℝ) (_hn : 0 < (n:ℝ)) (hx : x ∈ domain a) :
    track a x ∈ tube (Seg a) (safe 0) := by
  intro t _
  rw [track, dite_eq_left hx]
  exact hx.choose_spec.apart _ t.property

lemma integral_motion (hn : 0 < (n:ℝ)) (hx : x ∈ domain a) {t : ℝ} (ht : t ∈ Icc 0 a) :
    evolve t x - x = ∫ u in (0:ℝ)..t, rhs (evolve u x) := by
  have hn' : 0 < n := by exact_mod_cast hn
  have h := hx.choose_spec
  have sub : Icc 0 t ⊆ Icc 0 a := Icc_subset_Icc_right ht.2
  have eq := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (h.cont.mono sub)
    (fun u hu => h.deriv u (sub (Ioo_subset_Icc_self hu)))
    (ContinuousOn.intervalIntegrable_of_Icc ht.1 ((h.rhs_cont hn').mono sub))).symm
  rw [h.initial] at eq
  rw [h.evolve_eq hn' ht,eq]
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1
  intro u hu
  exact congrArg rhs (h.evolve_eq hn' (sub (Ioo_subset_Icc_self hu))).symm

theorem track_eq (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) (hx : x ∈ domain a) :
    defect ha rhs (track a x) = Orbit.const (Seg a) x := by
  apply ContinuousMap.ext
  intro t
  rw [defect,sub_apply,track_apply hn hx,vol_apply,const_at,sub_eq_iff_eq_add']
  rw [← sub_eq_iff_eq_add,integral_motion hn hx t.property]
  apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
  intro r hr
  rw [at_curve ha _ (show r ∈ Icc 0 a from ⟨hr.1.le,hr.2.le.trans t.property.2⟩),
    act_apply rhs_smooth.continuousOn (track_mem a hn hx),track_apply hn hx]

def coeff (a : ℝ) (hn : 0 < (n:ℝ)) (hx : x ∈ domain a) (hy : y ∈ domain a) :=
  rel hn (track_mem a hn hx) (track_mem a hn hy)

lemma coeff_val (hn : 0 < (n:ℝ)) (hx : x ∈ domain a) (hy : y ∈ domain a) (t : Seg a) :
    coeff a hn hx hy t = system (network (evolve t x) (evolve t y)) := by
  change system (network (track a x t) (track a y t)) = _
  rw [track_apply hn hx,track_apply hn hy]

/-- Secants of the actual flow use precisely the same propagator as its derivatives. -/
theorem track_sub (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) (hx : x ∈ domain a) (hy : y ∈ domain a) :
    track a x - track a y = solve ha (coeff a hn hx hy) (x-y) := by
  apply (inverse ha (coeff a hn hx hy)).injective
  have w := defect_sub ha hn (track_mem a hn hx) (track_mem a hn hy)
  rw [track_eq ha hn hx,track_eq ha hn hy,← map_sub] at w
  exact w.symm.trans ((inverse ha (coeff a hn hx hy)).apply_symm_apply _).symm

theorem smooth_track (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) (hx : x ∈ domain a) :
    ContDiffAt ℝ ∞ (track a) x ∧ HasFDerivAt (track a) (solve ha (coeff a hn hx hx)) x := by
  let c := Orbit.const (E:=State n) (Seg a)
  have e : EqOn (defect ha rhs ∘ track a) c (domain a) := fun _ hy => track_eq ha hn hy
  have d := defect_deriv ha (open_safe 0) rhs_smooth (track_mem a hn hx)
  have cv : ContDiff ℝ ∞ c := ContinuousLinearMap.contDiff (E:=State n)
    (F:=Path a (State n)) c
  have h := recover (open_tube (open_safe 0)) (defect_smooth ha (open_safe 0) rhs_smooth)
    (defect_inj ha hn) ((open_domain (by exact_mod_cast hn) ha).mem_nhds hx) (fun _ hy => track_mem a hn hy)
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


theorem smooth_fixed (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) (hx : x ∈ domain a) {t : ℝ} (ht : t ∈ Icc 0 a) :
    ContDiffAt ℝ ∞ (fun z => evolve t z) x ∧
      HasFDerivAt (fun z => evolve t z) (kernel ha (coeff a hn hx hx) ⟨t,ht⟩) x := by
  let v := (ContinuousMap.evalCLM ℝ (⟨t,ht⟩ : Seg a) (M:=State n))
  have same : (fun z => evolve t z) =ᶠ[𝓝 x] v ∘ track a := by
    filter_upwards [(open_domain (by exact_mod_cast hn) ha).mem_nhds hx] with y hy
    exact (track_apply hn hy ⟨t,ht⟩).symm
  obtain ⟨c,d⟩ := smooth_track ha hn hx
  have cv : ContDiff ℝ ∞ v := v.contDiff
  exact ⟨(cv.contDiffAt.comp x c).congr_of_eventuallyEq same,
    (v.hasFDerivAt.comp x d).congr_of_eventuallyEq same⟩

end
end NewtonI.Coordinates
