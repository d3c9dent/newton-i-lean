import CoulombR3.Section3.OrbitSecant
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

theorem rhs_smooth : ContDiffOn ℝ ∞ (rhs (n:=n)) (safe 0) := by
  apply contDiffOn_pi.mpr
  intro i
  unfold rhs
  apply ContDiffOn.prodMk (by fun_prop)
  suffices a : ContDiffOn ℝ ∞ (fun z : State n => ∑ j, coulombK (diff z i j)) (safe 0) from
    (contDiffOn_const (c:=(n:ℝ)⁻¹)).smul a
  apply ContDiffOn.sum
  intro j _
  by_cases h : i = j
  · subst j; simp [diff,contDiffOn_const]
  have l : ContDiffOn ℝ ∞ (fun v : State n => diff v i j) (safe 0) := by unfold diff; fun_prop
  have ne : ∀ z ∈ safe (n:=n) 0, diff z i j ≠ 0 :=
    fun _ hz => norm_pos_iff.mp (hz i j h)
  exact (((l.norm ℝ ne).pow 3).inv (fun z hz => pow_ne_zero 3 (norm_ne_zero_iff.mpr (ne z hz)))).smul l

theorem rhs_jacobian (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) :
    fderiv ℝ rhs x = system (bonds x x) := by
  suffices HasFDerivAt rhs (system (bonds x x)) x from this.fderiv
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have q : ContinuousAt (fun w : State n => system (bonds w x)) x :=
    system_cont.continuousAt.comp (f:=fun w => bonds w x)
      ((bonds_cont hn hx hx).comp (f:=fun w => (w,x)) (by fun_prop))
  have u : Tendsto (fun w => x+w) (𝓝 0) (𝓝 x) :=
    by simpa using (tendsto_const_nhds (x:=x) (f:=𝓝 (0:State n))).add tendsto_id
  filter_upwards [u ((open_safe 0).mem_nhds hx),u (q (Metric.ball_mem_nhds _ hε))] with v hv h
  change dist (system (bonds (x+v) x)) (system (bonds x x)) < ε at h
  rw [dist_eq_norm] at h
  rw [rhs_sub hn hv hx,add_sub_cancel_left,← sub_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _ h.le v

def rel (hn : 0 < (n:ℝ)) {u v : Path a (State n)}
    (hu : u ∈ tube (Seg a) (safe 0)) (hv : v ∈ tube (Seg a) (safe 0)) : Path a (Op (State n)) :=
  ⟨fun t => system (bonds (u t) (v t)),system_cont.comp (continuous_iff_continuousAt.mpr (by
    intro t
    exact (bonds_cont hn (hu (mem_univ t)) (hv (mem_univ t))).comp (f:=fun t => (u t,v t))
      (by fun_prop)))⟩

theorem defect_sub (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) {u v : Path a (State n)}
    (hu : u ∈ tube (Seg a) (safe 0)) (hv : v ∈ tube (Seg a) (safe 0)) :
    defect ha rhs u - defect ha rhs v = inverse ha (rel hn hu hv) (u-v) := by
  rw [defect,defect,inverse_val,sub_sub_sub_comm,← map_sub]
  congr 2
  apply ContinuousMap.ext
  intro t
  rw [sub_apply,act_apply rhs_smooth.continuousOn hu,act_apply rhs_smooth.continuousOn hv]
  exact rhs_sub hn (hu (mem_univ t)) (hv (mem_univ t))

theorem defect_inj (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) :
    InjOn (defect ha (rhs (n:=n))) (tube (Seg a) (safe 0)) := by
  intro u hu v hv eq
  have h := defect_sub ha hn hu hv
  rw [eq,sub_self] at h
  apply sub_eq_zero.mp
  apply (inverse ha (rel hn hu hv)).injective
  rw [← h, inverse_val, map_zero, map_zero, sub_zero]

end
end CoulombR3.Section3.Orbit
