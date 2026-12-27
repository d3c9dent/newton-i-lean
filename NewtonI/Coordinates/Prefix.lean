import NewtonI.Coordinates.Tune
import NewtonI.Outside.Closed
import NewtonI.Diagonal.Paper
import NewtonI.Pins.PaperMoments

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
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}

/-- A single threshold. All numerical requirements come before histories. -/
structure Tuned (bg : Background) {err : ℝ} {h : 0 < err}
    (ch : FixedChoice bg err h) (Mp : ℕ) (C₀ : ℝ) (n : ℕ) : Prop where
  tight : Tight bg err
  cutoff : 2 ≤ C₀
  time : trackCost bg Mp ch.B + 4 ≤ diagTime bg Mp ch.B
  base : EventualFacts bg err (diagTime bg Mp ch.B) h ch.B ch.c ch.A₀ C₀ n
  times : TimeFacts bg h ch.c ch.B Mp n
  moments : AllMoments bg h n
  num : Enough bg err ch.c n
  repeatOk : Trial.RepeatSize (qChoice bg err h) n
  traceOk : Trial.TraceSize (qChoice bg err h) bg.H bg.M bg.E n

theorem choose_fixed (bg : Background) (he : 0 < err) (Mp : ℕ) (hc : 2 ≤ C₀) :
    let η := pinErr bg (capError bg err)
    let hp := pinErr_pos bg (capError_pos bg he)
    
      ∃ ch : FixedChoice bg η hp, ∀ n ≥ ch.N0, Tuned bg ch Mp C₀ n := by
  let η := pinErr bg (capError bg err)
  have hp : 0 < η := pinErr_pos bg (capError_pos bg he)
  obtain ⟨ch,_,t,go⟩ := times_and_moments bg (capError_pos bg he) Mp hc
  have w : ∀ᶠ n in atTop, ch.N0 ≤ n ∧ Enough bg η ch.c n ∧
      Trial.RepeatSize (qChoice bg η hp) n ∧ Trial.TraceSize (qChoice bg η hp) bg.H bg.M bg.E n :=
    (eventually_ge_atTop _).and ((enough bg hp ch.hc).and
      ((Trial.repeat_eventual _).and (Trial.trace_eventual _ _ _ _ ch.hFits)))
  obtain ⟨N0,e⟩ := eventually_atTop.1 w
  refine ⟨{ch with N0 := N0},fun n hn => ?_⟩
  obtain ⟨m,r,k,j⟩ := e n hn
  obtain ⟨a,b,c⟩ := go n m
  exact ⟨tune bg he,hc,t,a,b,c,r,k,j⟩

theorem choose_tuned (bg : Background) (he : 0 < err) (Mp : ℕ) (hc : 2 ≤ C₀) :
    ∃ η : ℝ, ∃ hp : 0 < η, η ≤ err ∧
      ∃ ch : FixedChoice bg η hp, ∀ n ≥ ch.N0, Tuned bg ch Mp C₀ n := by
  exact ⟨_,pinErr_pos bg (capError_pos bg he),
    (pinErr_le bg _).trans (min_le_left _ _),choose_fixed bg he Mp hc⟩

/-- Conditions on one prefix before the first failed test. -/
structure PrefixOK (P : Trial A) (ch : FixedChoice bg err h) (C₀ : ℝ) : Prop where
  choice : P.q = qChoice bg err h
  clock : P.P.a.A₀ = ch.A₀
  stop : P.Stopped
  aggregate : P.aggregate C₀ (dg bg err)
  rankOK : P.rankControl (Physical.ranks bg err h) ch.c ch.B
  cycles : P.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg)
  star : P.starStop (Physical.ranks bg err h) ch.c ch.B (alpha bg) (xi bg err)

lemma PrefixOK.depth (a : PrefixOK P ch C₀) :
    2*(Focus.power stepK+1)*P.q.df ≤ P.q.D := by
  rw [a.choice]
  exact ch.hDepth

lemma PrefixOK.word (a : PrefixOK P ch C₀) (b : PrefixOK Q ch C₀)
    (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n) :
    P.WordData Q stepK C₀ (dg bg err) := by
  have trace {R : Trial A} (c : R.q = qChoice bg err h) : R.traceSize := by
    rw [Trial.traceSize,c,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1]
    exact s.traceOk
  refine ⟨a.stop,b.stop,?_,?_,trace a.choice,trace b.choice,?_,a.clock.trans b.clock.symm,
    a.depth,b.depth,a.aggregate,b.aggregate,zero_le_one,s.cutoff⟩
  · rw [Trial.repeatSize,a.choice]; exact s.repeatOk
  · rw [Trial.repeatSize,b.choice]; exact s.repeatOk
  · rw [Trial.L,Trial.L,a.choice,b.choice]

lemma PrefixOK.scale (a : PrefixOK P ch C₀) : A.b = (qChoice bg err h).b A.n := by
  rw [P.scale,a.choice]

lemma PrefixOK.facts (a : PrefixOK P ch C₀) (s : Tuned bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (i : ℕ) (hi : i ≤ (Gcut bg)) : P.PinFacts bg i :=
  (s.times rfl m P a.choice).1 a.stop i hi

structure Chosen (P : Trial A) (ch : FixedChoice bg err h) (C₀ : ℝ) (H : Full A.n) : Prop
    extends PrefixOK P ch C₀ where
  selected : eligible P (ranks bg err h) H ch.c ch.B (alpha bg) (eps bg err)
  boundary : ∃ G : Trial.Chart A, G.1.sub = H ∧
    P.Boundary (ranks bg err h) ch.c ch.B (alpha bg) (eps bg err) G

def backflow (P : Trial A) (bg : Background) := P.N^(-min (alpha bg) (P.L.chi/5)/2)

end
end NewtonI.Coordinates


