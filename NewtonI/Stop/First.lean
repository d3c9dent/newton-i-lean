import NewtonI.Stop.Graphs
import NewtonI.Stop.Dynamic
import NewtonI.Stop.Horizon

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

attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

lemma Known.clear (b : Known R q α₀) (ch : FixedChoice bg err h₀) (hc : 2 ≤ C₀) :
    Detect (fun x t => Safe ((R x).earlier t) ch C₀) := by
  refine ((b.noGraph ch).and (b.fields.and (b.impulses.and
    (b.depthClear.and (b.totalClear hc (dg bg err)))))).congr ?_
  intro x t
  exact ⟨fun ⟨j,l,g,p,r⟩ => ⟨j,l,g,p,r⟩,fun ⟨j,l,g,p,r⟩ => ⟨j,l,g,p,r⟩⟩

structure Ends (P : Trial A) (ch : FixedChoice bg err h₀) (C₀ : ℝ) : Prop where
  prior : Prior P ch C₀
  finish : Safe P ch C₀ → Barrier P

theorem first (b : Known R q α₀) (r : ∀ x, Barrier (R x))
    (ch : FixedChoice bg err h₀) (hc : 2 ≤ C₀) :
    ∃ S : X → Trial A, Known S q α₀ ∧
      ∀ x, (S x).P.x = (R x).P.x ∧ Ends (S x) ch C₀ := by
  obtain ⟨t,mt,h⟩ := (b.clear ch hc).first b.clock (fun x => (R x).P.origin)
  refine ⟨_,b.earlier mt,fun x => ⟨rfl,?_,?_⟩⟩
  · intro u hu
    rw [(R x).earlier_time (h x).1] at hu
    rw [shorter_twice _ hu.2.le]
    exact (h x).2.1 u hu
  intro s
  rw [(h x).2.2 s,(R x).earlier_end]
  exact r x

variable {F : NewtonBackground} (s₀ : Prices F ch Mp C₀ a C D A.n)
    (m : Matches bg A A.n)
include s₀ m in
theorem Ends.use (j : Ends P ch C₀)
    (z : P.P.x ∈ Start.Admitted F bg err ch.A₀ A.n)
    (v : P.q = qChoice bg err h₀) (clock : P.P.a.A₀ = ch.A₀) (ok : Accurate A ch C P.P.x)
    (r : P.rankControl (ranks bg err h₀) ch.c ch.B →
      P.Terminal (ranks bg err h₀) ch.c ch.B) :
    0 < P.P.s ∧ Usable P ch C₀ C ∧ (Safe P ch C₀ → P.P.s = A.T) := by
  have ps : 0 < P.P.s := by
    by_contra! o
    have e := le_antisymm o P.P.origin
    have l := j.finish (safe_zero e z v clock s₀.nodes.cut)
    have f : P.P.s = A.T := by
      apply l
      rw [e,P.P.regular.initial]
      apply safe_mono _ (Pair.start_safe P.init.start)
      unfold barrier
      apply (half_le_self (Real.rpow_nonneg P.nn.le _)).trans
      rw [←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith [P.q.hf])
    exact A.D.B.hT.ne (e.symm.trans f)
  have u := at_first j.prior ps s₀ m v clock ok r
  exact ⟨ps,u,fun g => u.end_time (j.finish g)⟩


end
end NewtonI.Stop
