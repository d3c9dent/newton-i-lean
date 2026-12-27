import NewtonI.Rates.Error

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Rates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8192
open scoped NewtonI.Descent
open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open NewtonI.Tree
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B T b κ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {I : Initial} {ht : 0 < T} {hT : T ≤ I.T₀}

open CoulombR3.Section3.Stop (Decay)
open SimpleGraph
open Physical.Prefix
set_option linter.unusedSectionVars false
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




variable (P : Trial A)

lemma velocity (i : Fin A.n) (ht : t ∈ P.P.J) :
    P.vs i t ≤ ‖pulse P i t‖ + A.D.B.L0*P.accum i t := by
  have he : P.refV i t - (P.P.x i).2 = ∫ v in (0:ℝ)..t, P.refE i v :=
    A.D.B.hΦ_ode_vel t (P.P.full ht) _
  have eq : P.P.V i t - P.refV i t = pulse P i t + P.err i t := by
    rw [pulse,deviation,Trial.err,intervalIntegral.integral_sub
      ((P.P.cE i).mono (P.sub_I ht)).intervalIntegrable
      ((P.c_refE i).mono (P.sub_I ht)).intervalIntegrable,← he]
    abel
  rw [vs,eq]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (P.err_le i ht))

def multiplier (L : ℝ) := 2 + (1+L)*gron L

lemma multiplier_pos (h : 0 ≤ L) : 0 < multiplier L := by
  unfold multiplier gron
  positivity

lemma stability (i : Fin A.n) (p : ∀ u ∈ P.P.J, ‖pulse P i u‖ ≤ M) (ht : t ∈ P.P.J) :
    atTime A.D.B P.P.x i t ≤ multiplier A.D.B.L0 * M := by
  have hm := (norm_nonneg _).trans (p _ P.P.zero)
  have l := A.D.B.hL0
  have q (u) (hu : u ∈ P.P.J) : P.vs i u ≤ M + A.D.B.L0*P.accum i u :=
    (velocity P i hu).trans (add_le_add (p u hu) le_rfl)
  have x (u) (hu : u ∈ P.P.J) : P.shift i u ≤ P.gr * M := by
    refine gronwall_shift_bound (Z:=P.shift i) (A:=fun _ => M)
      P.P.origin (P.P.duration.trans A.D.B.hT_le_one) l (P.cshift i)
      (fun _ _ => norm_nonneg _) continuousOn_const (fun _ _ => hm)
      (fun _ _ _ _ _ => le_rfl) ?_ u hu
    intro v hv
    have ig := (((P.c_accum i).const_mul A.D.B.L0).mono (P.sub_I hv)).intervalIntegrable
      (μ:=volume)
    refine (P.shift_le i hv).trans ((intervalIntegral.integral_mono_on hv.1
      ((P.cvs i).mono (P.sub_I hv)).intervalIntegrable
      ((intervalIntegrable_const (c:=M)).add ig)
      (fun _ hw => q _ (Icc_subset_Icc_right hv.2 hw))).trans ?_)
    rw [intervalIntegral.integral_add intervalIntegrable_const ig,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul]
    exact add_le_add (mul_le_of_le_one_left hm (P.time_one hv)) le_rfl
  have a : P.accum i t ≤ P.gr*M := by
    refine (intervalIntegral.integral_mono_on ht.1
      ((P.cshift i).mono (P.sub_I ht)).intervalIntegrable
      (intervalIntegrable_const (c:=P.gr*M)) (fun _ hw => x _ (Icc_subset_Icc_right ht.2 hw))).trans ?_
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact mul_le_of_le_one_left (mul_nonneg P.gr_pos.le hm) (P.time_one ht)
  rw [atTime_eq P i ht]
  refine (add_le_add (add_le_add (x _ ht) ((q _ ht).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left a l)))) (p _ ht)).trans_eq ?_
  unfold multiplier gr
  ring

def budget (P : Trial A) (i : Fin A.n) :=
  allowance A.n P.q.γ P.q.C₁ A.T + (P.q.K:ℝ)*charge A.n A.b (P.topW i)

lemma pulse_bound (s : P.Stopped) (i : Fin A.n) (ht : t ∈ P.P.J) :
    ‖pulse P i t‖ ≤ budget P i := by
  have q : pulse P i t = P.P.smooth i (P.maskAt i) t + P.retainedForce i t := by
    rw [pulse,P.deviation_eq i ht]
    abel
  rw [q]
  exact (norm_add_le _ _).trans (add_le_add
    ((s.smooth i t ht).trans (allowance_mono P.P.sample P.q.cost.le _ (P.P.full ht).2))
    (P.kept_cost s i ht (P.Wp i).le le_rfl))

lemma strong (s : P.Stopped) (last : P.P.s = A.T) (i : Fin A.n) :
    A.D.B.err P.P.size P.P.x i ≤ strongError A.D.B P.P.x i ∧
    strongError A.D.B P.P.x i ≤ multiplier A.D.B.L0 * budget P i := by
  have d : P.P.x ∈ domain A.D.B.T := by
    change P.P.x ∈ domain A.T
    rw [← last]
    exact ⟨_,P.P.regular⟩
  apply error_bound _ d
  intro t ht
  exact stability P i (fun _ => pulse_bound P s i) (show t ∈ P.P.J by rwa [J,last])


end
end NewtonI.Rates
