import NewtonI.Stop.Detect
import NewtonI.Lifetime

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open Pair Weights Passage FirstEquality
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {q : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}

/-- Information about samples, including a measurable family of regular trajectories
up to the (possibly sample-dependent) time of observation. -/
structure Known (R : X → Trial A) (q : Settings) (α₀ : Arc.Parameters) : Prop where
  settings : ∀ x, (R x).q = q
  params : ∀ x, (R x).P.a = α₀
  origin : Measurable fun x => (R x).P.x
  clock : Measurable fun x => (R x).P.s
  phase : Measurable fun x : X × ℝ => (R x.1).P.z (clampAt 0 A.T x.2)

lemma Known.live (b : Known R q α₀) (mt : Measurable τ) :
    Measurable (fun x => (R x).liveTime (τ x)) :=
  b.clock.min (measurable_const.max mt)

lemma Known.read (b : Known R q α₀) (mt : Measurable τ)
    (ht : ∀ x, τ x ∈ (R x).P.J) : Measurable (fun x => (R x).P.z (τ x)) := by
  convert (b.phase.comp (measurable_id.prodMk mt)) using 1
  funext x
  exact congrArg (R x).P.z (clamp_on ((R x).P.full (ht x))).symm

lemma Known.earlier (b : Known R q α₀) (mt : Measurable τ) :
    Known (fun x => (R x).earlier (τ x)) q α₀ :=
  ⟨b.settings,b.params,b.origin,b.live mt,b.phase⟩

lemma Known.comp (b : Known R q α₀) {y : Y → X} (m : Measurable y) :
    Known (fun t => R (y t)) q α₀ :=
  ⟨fun _ => b.settings _,fun _ => b.params _,b.origin.comp m,b.clock.comp m,
    b.phase.comp ((m.comp measurable_fst).prodMk measurable_snd)⟩

section Chart
variable {d T : ℝ} (Z : Particles.Chart n T d) (hT : 0 ≤ T)
include hT

lemma clip_mem (t : ℝ) : clampAt 0 T t ∈ Icc 0 (T+1) :=
  Icc_subset_Icc_right (by linarith : T ≤ T+1) (clamp_mem hT t)

lemma phase_cont (x : State n) :
    Continuous (fun t => Z.traj x (clampAt 0 T t)) :=
  (Z.cont x).comp_continuous (by unfold clampAt;fun_prop) (clip_mem hT)

lemma phase_meas (t : ℝ) :
    Measurable (fun x => Z.traj x (clampAt 0 T t)) := by
  have w : LipschitzWith (Real.exp (Z.K*(T+1))).toNNReal (fun x => Z.traj x (clampAt 0 T t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (Real.exp_pos _).le,mul_comm]
    exact Z.stable x y _ (clip_mem hT t)
  exact w.continuous.measurable

lemma detects_distance {x : X → State n} (m : Measurable x) (r : ℝ) :
    Detect (fun y t => Z.traj (x y) (clampAt 0 T t) ∈ Particles.safe r) := by
  unfold Particles.safe CoulombR3.Section2.Particles.safe
  simp only [mem_ofPred_eq]
  refine Detect.all fun i => Detect.all fun j => Detect.given fun _ =>
    Detect.lt (fun _ => continuous_const) ?_ (fun _ => measurable_const) ?_
  · intro y
    have c := phase_cont Z hT (x y)
    unfold CoulombR3.Section2.Particles.diff
    exact (((continuous_apply i).comp c).fst.sub ((continuous_apply j).comp c).fst).norm
  intro t
  have v := (phase_meas Z hT t).comp m
  exact (((measurable_pi_apply i).comp v).fst.sub ((measurable_pi_apply j).comp v).fst).norm


theorem regular_until {x : X → State n} (m : Measurable x)
    {r : ℝ} (hr : d < r) (hd : 0 < d) (hx : ∀ y, x y ∈ Particles.safe r) :
    ∃ s : X → ℝ, Measurable s ∧ ∀ y, s y ∈ Icc 0 T ∧
      Particles.Regular (x y) (s y) (Z.traj (x y)) ∧
      (Z.traj (x y) (s y) ∈ Particles.safe r → s y = T) := by
  obtain ⟨s,ms,h⟩ := (detects_distance Z hT m r).first measurable_const (fun _ => hT)
  refine ⟨s,ms,?_⟩
  intro y
  obtain ⟨sy,prior,sl⟩ := h y
  refine ⟨sy,Z.regular hd (by linarith [sy.2]) ?_,fun h => sl (by rwa [clamp_on sy])⟩
  intro t ht i j ij
  rcases eq_or_lt_of_le sy.1 with z|p
  · have eq := le_antisymm (ht.2.trans z.ge) ht.1
    rw [eq,Z.initial]
    exact hr.trans (hx y _ _ ij)
  let g := fun u => ‖diff (Z.traj (x y) (clampAt 0 T u)) i j‖
  have c := phase_cont Z hT (x y)
  have f : Continuous g :=
    (((continuous_apply i).comp c).fst.sub ((continuous_apply j).comp c).fst).norm
  have w := closure_minimal (show Ico 0 (s y) ⊆ {u | r ≤ g u} from
    fun u hu => (prior u hu i j ij).le) (isClosed_le continuous_const f)
  rw [closure_Ico p.ne] at w
  have v : r ≤ g t := w ht
  unfold g at v
  rw [clamp_on (show t ∈ Icc 0 T from ⟨ht.1,ht.2.trans sy.2⟩)] at v
  exact hr.trans_le v

end Chart

end
end NewtonI.Stop


