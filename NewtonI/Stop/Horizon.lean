import NewtonI.Stop.Chart
import NewtonI.Stop.Alerts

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

def baseSet (A : Cover.Family) : Set (State A.n) :=
  {x | (∀ i, ‖x i‖ ≤ A.M) ∧ x ∈ Pair.start A.n A.b ∧ x ∈ Particles.matching A.n A.b ∧
    ∀ i j, i ≠ j → binary A.b x i j → Binary.select i j x ∈ A.valid}

lemma base_meas (A : Cover.Family) : MeasurableSet (baseSet A) := by
  have c : MeasurableSet {x : State A.n | ∀ i, ‖x i‖ ≤ A.M} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const
  simp only [baseSet,ofPred_and]
  refine c.inter ((Pair.start_meas _ _).inter ((Particles.matching_meas _ _).inter ?_))
  simp only [imp_iff_not_or,ofPred_forall,ofPred_or]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  refine MeasurableSet.union (MeasurableSet.iInter fun _ => by simp) ?_
  exact (Particles.binary_meas A.b i j).compl.union
    (A.valid_meas.preimage (show Measurable (Binary.select i j) by unfold Binary.select; fun_prop))

def barrier (q : Settings) (n : ℕ) := (n:ℝ)^(-1-q.df)/2

def Barrier (P : Trial A) :=
  (P.P.z P.P.s ∈ Particles.safe (barrier P.q A.n) → P.P.s = A.T)

theorem horizon (x : X → State A.n) (m : Measurable x)
    (h : ∀ y, x y ∈ baseSet A) (b : A.b = q.b A.n)
    (ok : q.Ready A.T A.H A.M A.D.B.L0 α₀ (Prefix.profilePower A) A.p A.n) :
    ∃ R : X → Trial A, Known R q α₀ ∧ ∀ y, (R y).P.x = x y ∧ Barrier (R y) := by
  have hn : 1 ≤ (A.n:ℝ) := by linarith [ok.sample]
  have hp := zero_lt_one.trans_le hn
  have j : 0 < A.n := by exact_mod_cast hp
  have w : 0 < barrier q A.n := by unfold barrier;positivity
  have u : barrier q A.n ≤ (A.n:ℝ)⁻¹ := by
    apply (half_le_self (Real.rpow_nonneg hp.le _)).trans
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [q.hf])
  obtain ⟨Z⟩ := chart_exists j A.D.B.hT.le (half_pos w)
  obtain ⟨d,md,g⟩ := regular_until Z A.D.B.hT.le m (half_lt_self w) (half_pos w)
    (fun y => safe_mono u (Pair.start_safe (h y).2.1))
  let p (y : X) : Prefix A := ⟨α₀,x y,Z.traj (x y),d y,ok.sample,
    (g y).1.1,(g y).1.2,(g y).2.1⟩
  let r (y : X) : Trial A := ⟨q,p y,⟨(h y).1,(h y).2.1,(h y).2.2.1,(h y).2.2.2⟩,b,ok⟩
  refine ⟨r,⟨fun _ => rfl,fun _ => rfl,m,md,?_⟩,fun y => ⟨rfl,(g y).2.2⟩⟩
  exact (measurable_uncurry_of_continuous_of_measurable
    (u:=fun t y => Z.traj (x y) (clampAt 0 A.T t)) (fun y => phase_cont Z A.D.B.hT.le (x y))
      (fun t => (phase_meas Z A.D.B.hT.le t).comp m)).comp measurable_swap

lemma Usable.end_time (v : Usable P ch C₀ C) (g : Barrier P) : P.P.s = A.T := by
  apply g
  intro i j ij
  exact (half_lt_self (Real.rpow_pos_of_pos P.nn _)).trans_le
    (v.bulk.distance i j ij _ (right_mem_Icc.mpr P.P.origin))

end
end NewtonI.Stop



