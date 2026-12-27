import NewtonI.Stop.Prior
import NewtonI.Stop.Masked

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

variable (h : Prior P ch C₀) (ps : 0 < P.P.s)
include h ps

lemma first_total (hc : 2 ≤ C₀) : P.aggregate C₀ (dg bg err) := by
  have w := take_limit ps (c_aggregate P hc)
    (continuous_const (y:=dg bg err * Real.log P.N)) (fun t ht => (h t ht).total)
  rw [P.earlier_end] at w
  exact w

lemma first_depth (e : Edge A.n) (ne : ¬ P.P.tiny e) :
    (P.G.path e).φ (P.G.w e) * P.G.θ e ≤ P.N^P.q.df := by
  have w := take_limit ps (c_depth P e) (continuous_const (y:=P.N^P.q.df))
    (fun t ht => (h t ht).depth e ne)
  simpa only [P.earlier_end] using w

lemma first_impulse (e : Edge A.n) :
    P.P.I e.l e.r ≤ A.b^100*Real.sqrt ((P.G.path e).Z*P.G.w e/P.N) := by
  have y : Continuous (fun t => A.b^100*Real.sqrt
      ((P.G.path e).Z*(P.earlier t).G.w e/P.N)) :=
    continuous_const.mul ((continuous_const.mul (P.c_weight e)).div_const _).sqrt
  have w := take_limit ps (c_impulse P e) y (fun t ht => (h t ht).impulses.1 e)
  simpa only [P.earlier_end] using w

lemma first_incident (e : Edge A.n) (ne : ¬ P.P.tiny e) :
    P.P.I e.l e.r ≤ A.b^100*P.G.Q e := by
  have w := take_limit ps (c_impulse P e) (continuous_const (y:=A.b^100*P.G.Q e))
    (fun t ht => (h t ht).impulses.2 e ne)
  simpa only [P.earlier_end] using w

lemma first_smooth (i : Fin A.n) (t : ℝ) (ht : t ∈ P.P.J) :
    ‖P.P.smooth i (P.maskAt i) t‖ ≤ allowance A.n P.q.γ P.q.C₁ t := by
  have v : Continuous (fun r => fieldMargin (P.earlier r) i t) :=
    (c_field P i).comp (f := fun r : ℝ => (r,t)) (continuous_id.prodMk (continuous_const (y:=t)))
  have w := take_limit ps v (continuous_const (y:=0))
    (fun r hr => (smooth_iff _).mp (h r hr).smooth i t (P.P.full ht))
  simpa only [P.earlier_end,fieldMargin,P.live_eq ht,sub_nonpos] using w

variable {F : NewtonBackground} (s₀ : Prices F ch Mp C₀ a C D A.n)
  (m : Matches bg A A.n) (q : P.q = qChoice bg err h₀)

include s₀ m q in
theorem stopped : P.Stopped := by
  obtain ⟨star,adj,_⟩ := control s₀ m q (first_rank h ps)
  exact ⟨first_local h ps adj,star,first_smooth h ps,
    first_impulse h ps,first_incident h ps,first_depth h ps⟩

include s₀ m q in
theorem at_first (clock : P.P.a.A₀ = ch.A₀) (ok : Accurate A ch C P.P.x)
    (r : P.rankControl (ranks bg err h₀) ch.c ch.B →
      P.Terminal (ranks bg err h₀) ch.c ch.B) : Usable P ch C₀ C := by
  have v := first_rank h ps
  have s := stopped h ps s₀ m q
  refine ⟨⟨q,clock,s,first_total h ps s₀.nodes.cut,v,first_loop h ps,first_star h ps⟩,
    first_pin h ps q s.tests,first_groups h ps,ok P q rfl s v,?_,
    (s₀.nodes.base.graphs rfl P v).1,(control s₀ m q v).2.2.1,r v⟩
  intro e he t ht
  have y := ((P.tracked s he).1 t ht).1
  have j : 0 < A.S := A.D.hs
  linarith only [y,j]

end
end NewtonI.Stop

