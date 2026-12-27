import NewtonI.Sync.Graph

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

def liveTime (t : ℝ) := min R.P.s (max 0 t)
lemma liveTime_mem (t : ℝ) : R.liveTime t ∈ R.P.J :=
  ⟨le_min R.P.origin (le_max_left ..),min_le_left ..⟩
lemma live_eq (ht : t ∈ R.P.J) : R.liveTime t = t := by
  rw [liveTime,max_eq_right ht.1,min_eq_right ht.2]
lemma c_live : Continuous R.liveTime := by unfold liveTime;fun_prop
lemma live_sub (t : ℝ) : Icc 0 (R.liveTime t) ⊆ R.P.J := Icc_subset_Icc_right (R.liveTime_mem t).2

def earlier (t : ℝ) : Trial A where
  q := R.q
  P := { R.P with
    s := R.liveTime t
    origin := (R.liveTime_mem t).1
    duration := (R.P.full (R.liveTime_mem t)).2
    regular := ⟨R.P.regular.initial,fun _ h => R.P.regular.deriv _ (R.live_sub t h),
      fun _ h => R.P.regular.apart _ (R.live_sub t h)⟩ }
  init := ⟨R.init.compact,R.init.start,R.init.matching,R.init.valid⟩
  scale := R.scale
  ready := R.ready

lemma earlier_end : R.earlier R.P.s = R := by
  unfold earlier
  simp only [live_eq R (right_mem_Icc.mpr R.P.origin)]
lemma earlier_time (ht : t ∈ R.P.J) : (R.earlier t).P.s = t := R.live_eq ht
lemma unchanged (t : ℝ) (e : Edge A.n) :
    ((R.earlier t).G.extra e).B = (R.G.extra e).B := rfl

lemma c_raw (e : Edge A.n) :
    Continuous (fun t => ((R.earlier t).G.path e).raw.pos) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    ((R.G.path e).raw.cont.intervalIntegrable_of_Icc (μ:=volume) R.P.origin) left_mem_uIcc
  rw [uIcc_of_le R.P.origin] at h
  exact h.comp_continuous R.c_live R.liveTime_mem

lemma c_factor (e : Edge A.n) :
    Continuous (fun t => ((R.earlier t).G.extra e).Λ) := by
  let P := R.G.path e
  change Continuous (fun t => if P.slow A.b R.q.c then
    1+P.N^R.q.D*P.ψ ((R.earlier t).G.path e).raw.pos else 1)
  by_cases h : P.slow A.b R.q.c
  · simp only [ite_eq_left h]
    exact continuous_const.add (continuous_const.mul ((ramp_cont _ _).comp (R.c_raw e)))
  · simp only [ite_eq_right h];exact continuous_const

end
end NewtonI.Physical.Trial
