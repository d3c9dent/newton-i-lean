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

lemma c_integ {X Y : Type} [TopologicalSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {z : ℝ → Y} (h : ContinuousOn z P.P.J)
    {u : X → ℝ} (b : Continuous u) (inc : ∀ x, u x ∈ P.P.J) :
    Continuous (fun x => ∫ r in (0:ℝ)..u x, z r) := by
  have t := intervalIntegral.continuousOn_primitive_interval'
    (h.intervalIntegrable_of_Icc (μ:=volume) P.P.origin) left_mem_uIcc
  rw [uIcc_of_le P.P.origin] at t
  exact t.comp_continuous b inc

lemma c_impulse (P : Trial A) (e : Edge A.n) :
    Continuous (fun t => (P.earlier t).P.I e.l e.r) := by
  have h : ContinuousOn (impulseDensity (A.n:ℝ)⁻¹ (P.P.y e.l e.r)) P.P.J :=
    continuousOn_const.mul (((P.P.cy e.l e.r).norm.pow 2).inv₀
      fun t ht => pow_ne_zero _ (P.P.rr e.ne ht).ne')
  exact c_integ h P.c_live P.liveTime_mem

lemma shorter (P : Trial A) (t u : ℝ) :
    (P.earlier t).liveTime u = min (P.liveTime t) (max 0 u) := rfl

lemma joint (P : Trial A) :
    Continuous (fun p : ℝ × ℝ => (P.earlier p.1).liveTime p.2) :=
  (P.c_live.comp continuous_fst).inf (continuous_const.sup continuous_snd)

lemma clip_at (P : Trial A) (s t : ℝ) :
    (P.earlier s).liveTime t ∈ P.P.J :=
  P.live_sub _ ((P.earlier s).liveTime_mem _)

lemma radius_entry (P : Trial A) (e : Edge A.n) :
    P.G.p e = sInf ((fun t => P.P.r e.l e.r (P.liveTime t)) '' A.I) := by
  have z : P.G.τ e ∈ P.P.J := P.G.nearest e
  have m : IsLeast ((fun t => P.P.r e.l e.r (P.liveTime t)) '' A.I) (P.G.p e) := by
    refine ⟨⟨P.G.τ e,P.P.full z,?_⟩,?_⟩
    · change P.P.r e.l e.r (P.liveTime (P.G.τ e)) = _; rw [P.live_eq z]; rfl
    rintro _ ⟨t,_,rfl⟩
    exact P.G.minimal e _ (P.liveTime_mem t)
  exact m.csInf_eq.symm

lemma c_min (P : Trial A) (e : Edge A.n) :
    Continuous (fun t => (P.earlier t).G.p e) := by
  simp_rw [radius_entry]
  apply isCompact_Icc.continuous_sInf
  exact (P.P.cy e.l e.r).norm.comp_continuous (joint P) (fun x => clip_at P x.1 x.2)

lemma c_theta (P : Trial A) (e : Edge A.n) :
    Continuous (fun t => (P.earlier t).G.θ e) := by
  refine ((continuous_const (y:=P.N) |>.mul (c_min P e)).mul
    (continuous_const (y:=P.G.Q e^2))).inv₀ ?_
  exact fun t => (mul_pos (mul_pos P.nn ((P.earlier t).G.pp e)) (pow_pos (P.G.QQ e) 2)).ne'

lemma c_depth (P : Trial A) (e : Edge A.n) :
    Continuous (fun t => ((P.earlier t).G.path e).φ ((P.earlier t).G.w e) *
      (P.earlier t).G.θ e) :=
  ((ramp_cont (P.N^(0.08:ℝ)) (P.N^(0.1:ℝ))).comp (P.c_weight e)).mul (c_theta P e)

lemma c_penalty (P : Trial A) (hc : 2 ≤ C₀) (e : Edge A.n) :
    Continuous (fun t => (P.earlier t).penalty C₀ e) := by
  change Continuous (fun t => if P.N^(-P.q.c) ≤ P.G.Q e then
    max 0 (Real.log ((P.earlier t).G.θ e/C₀)) else (0:ℝ))
  by_cases b : P.N^(-P.q.c) ≤ P.G.Q e
  · simp only [ite_eq_left b]
    exact continuous_const.sup (((c_theta P e).div_const _).log fun t =>
      (div_pos ((P.earlier t).G.θ_pos e) (by linarith : 0 < C₀)).ne')
  simp only [ite_eq_right b]
  exact continuous_const

lemma c_aggregate (P : Trial A) (hc : 2 ≤ C₀) :
    Continuous (fun t => sumCost (P.earlier t) C₀) :=
  continuous_finsetSum _ (fun e _ => c_penalty P hc e)

end
end NewtonI.Stop
