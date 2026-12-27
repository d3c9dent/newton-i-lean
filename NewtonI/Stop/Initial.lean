import NewtonI.Stop.Conditions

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

open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open Pair Weights Passage
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

lemma radius_zero (z : P.P.s = 0) (e : Edge A.n) :
    P.G.p e = Particles.radius P.P.x e.l e.r := by
  have h : P.G.τ e ∈ P.P.J := P.G.nearest e
  have he : P.G.τ e = 0 := le_antisymm (h.2.trans z.le) h.1
  change P.P.r e.l e.r (P.G.τ e) = _
  rw [he,Prefix.r,P.P.y_zero]
  rfl

lemma theta_zero (z : P.P.s = 0) (h : ¬ P.P.tiny e) : P.G.θ e < 1 := by
  have g := ((Pair.start_iff _ _).mp P.init.start e.l e.r e.ne).2 h
  have hq : P.G.Q e = speedScale P.P.x e.l e.r := P.P.pulseQ e.ne
  rw [Local.Edges.θ,radius_zero z,hq]
  exact inv_lt_one_of_one_lt₀ ((Real.one_le_sqrt.mpr A.b1).trans_lt g)

lemma no_tiny (q : P.q = qChoice bg err h₀) (he : P.N^(-P.q.c) ≤ P.G.Q e) :
    ¬ P.P.tiny e := by
  intro r
  have b := he.trans (P.binary_Q r)
  rw [Cover.Family.S,A.scale,Pair.scale,P.scale,Settings.b] at b
  change P.N^(-P.q.c) ≤ P.N^(-(1:ℝ)/3) * P.N^P.q.κ at b
  rw [← Real.rpow_add P.nn] at b
  have u : -P.q.c ≤ -(1:ℝ)/3+P.q.κ := (Real.rpow_le_rpow_left_iff P.G.N_one).mp b
  rw [q] at u
  change -cf bg err ≤ -(1:ℝ)/3+kappa bg err at u
  linarith only [u,cf_tenth bg h₀,kappa_cf bg h₀]

lemma penalty_zero (z : P.P.s = 0) (q : P.q = qChoice bg err h₀)
    (h : 2 ≤ C₀) (e : Edge A.n) : P.penalty C₀ e = 0 := by
  unfold penalty
  split
  next g =>
    have d := theta_zero z (no_tiny q g)
    have t := div_pos (P.G.θ_pos e) (show 0 < C₀ by linarith)
    exact max_eq_left (Real.log_nonpos t.le ((div_le_one (by linarith)).mpr (by linarith)))
  rfl

lemma safe_zero {F : NewtonBackground} (z : P.P.s = 0)
    (start : P.P.x ∈ Start.Admitted F bg err ch.A₀ A.n)
    (q : P.q = qChoice bg err h₀) (a : P.P.a.A₀ = ch.A₀) (hc : 2 ≤ C₀) :
    Safe P ch C₀ := by
  have n : 1 < A.n := by have := P.thre; omega
  have hp := P.nn
  have hb := A.bp
  have hh := probeH_pos n
  have hl := probeLog_pos n
  have ht := P.q.cost
  have hn := P.P.nn
  have zi (e : Edge A.n) : P.P.I e.l e.r = 0 := by simp [Prefix.I,Passage.total,z]
  refine ⟨graph_zero z start q a,?_,⟨?_,?_⟩,?_,?_⟩
  · intro i t h
    have y : t = 0 := le_antisymm (h.2.trans z.le) h.1
    rw [y,Prefix.smooth,intervalIntegral.integral_same,norm_zero]
    unfold allowance varrho
    positivity
  · intro e
    rw [zi]
    exact mul_pos (by positivity)
      (Real.sqrt_pos.mpr (div_pos (mul_pos (P.G.path e).ZZ (P.G.ww e)) hp))
  · intro e _
    rw [zi]
    exact mul_pos (by positivity) (P.G.QQ e)
  · intro e he
    exact (mul_le_of_le_one_left (P.G.θ_pos e).le (ramp_one _ _ _)).trans_lt
      ((theta_zero z he).trans_le (Real.one_le_rpow P.one P.q.hf.le))
  unfold TotalClear sumCost
  simp only [penalty_zero z q hc,Finset.sum_const_zero]
  exact mul_pos (dg_pos bg h₀) (Real.log_pos P.G.N_one)

end
end NewtonI.Stop

