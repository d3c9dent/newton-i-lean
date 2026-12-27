import NewtonI.Domain
import NewtonI.Secant.Matrix
import CoulombR3.Section3.OrbitTransfer

/-! Newton-I §6.3. The attractive sign is on the interaction network only.
Adapted from CoulombR3.Section3.OrbitRhs. -/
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

abbrev network (x y : State n) : Network n := -bonds x y

lemma network_cont (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) (hy : y ∈ safe 0) :
    ContinuousAt (fun p : State n × State n => network p.1 p.2) (x,y) :=
  (bonds_cont hn hx hy).neg

theorem rhs_sub (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) (hy : y ∈ safe 0) :
    rhs x - rhs y = system (network x y) (x-y) := by
  funext i
  apply Prod.ext
  · rfl
  · have h := congrArg (fun z : State n => (z i).2) (Orbit.rhs_sub hn hx hy)
    simp only [Pi.sub_apply,Prod.snd_sub,system_at] at h
    simp only [Pi.sub_apply,Prod.snd_sub,rhs,acc,system_at,network,Pi.neg_apply]
    change -_ - -_ = ∑ j, - ((bonds x y i j) (diff (x-y) i j))
    rw [Finset.sum_neg_distrib]
    rw [show (∑ j, (bonds x y i j) (diff (x-y) i j)) = _ from h.symm]
    simp only [CoulombR3.Section2.Particles.rhs, diff]
    abel

theorem rhs_smooth : ContDiffOn ℝ ∞ (rhs (n:=n)) (safe 0) := by
  apply contDiffOn_pi.mpr
  intro i
  unfold rhs acc
  apply ContDiffOn.prodMk (by fun_prop)
  suffices a : ContDiffOn ℝ ∞ (fun z : State n => ∑ j, coulombK (diff z i j)) (safe 0) from
    ((contDiffOn_const (c:=(n:ℝ)⁻¹)).smul a).neg
  apply ContDiffOn.sum
  intro j _
  by_cases h : i = j
  · subst j; simp [diff,CoulombR3.Section2.Particles.diff,contDiffOn_const]
  have l : ContDiffOn ℝ ∞ (fun v : State n => diff v i j) (safe 0) := by unfold diff CoulombR3.Section2.Particles.diff; fun_prop
  have ne : ∀ z ∈ safe (n:=n) 0, diff z i j ≠ 0 :=
    fun _ hz => norm_pos_iff.mp (hz i j h)
  exact (((l.norm ℝ ne).pow 3).inv (fun z hz => pow_ne_zero 3 (norm_ne_zero_iff.mpr (ne z hz)))).smul l

theorem rhs_jacobian (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) :
    fderiv ℝ rhs x = system (network x x) := by
  suffices HasFDerivAt rhs (system (network x x)) x from this.fderiv
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have q : ContinuousAt (fun w : State n => system (network w x)) x :=
    system_cont.continuousAt.comp (f:=fun w => network w x)
      ((network_cont hn hx hx).comp (f:=fun w => (w,x)) (by fun_prop))
  have u : Tendsto (fun w => x+w) (𝓝 0) (𝓝 x) :=
    by simpa using (tendsto_const_nhds (x:=x) (f:=𝓝 (0:State n))).add tendsto_id
  filter_upwards [u ((open_safe 0).mem_nhds hx),u (q (Metric.ball_mem_nhds _ hε))] with v hv h
  change dist (system (network (x+v) x)) (system (network x x)) < ε at h
  rw [dist_eq_norm] at h
  rw [rhs_sub hn hv hx,add_sub_cancel_left,← sub_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _ h.le v

def rel (hn : 0 < (n:ℝ)) {u v : Path a (State n)}
    (hu : u ∈ tube (Seg a) (safe 0)) (hv : v ∈ tube (Seg a) (safe 0)) : Path a (Op (State n)) :=
  ⟨fun t => system (network (u t) (v t)),system_cont.comp (continuous_iff_continuousAt.mpr (by
    intro t
    exact (network_cont hn (hu (mem_univ t)) (hv (mem_univ t))).comp (f:=fun t => (u t,v t))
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
end NewtonI.Coordinates
