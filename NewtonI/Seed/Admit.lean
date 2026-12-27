import NewtonI.Seed.Window
import NewtonI.Plain.Identity
import CoulombR3.Section3.SeedTime

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t} {u : Pins.Times A.n}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)

def timesOf (P : Trial A) (bg : Background) (B : ℝ) (p : PinLedger.Plan H) (pr : P.Prescribed Mp) :=
  Pins.admissible H A.T P.P.sample B (clockBudget bg Mp)
    (pairException P (d2 bg)) (P.goodQ bg pr (p.iq P))

lemma project_in (s : P.Stopped) (x : H ∈ retained P ch (subgraph t))
    (r : Playback P bg (decode t) t.q.order.moves) (a : t.F = marks P bg H)
    (w : Records P bg (decode t) (book t d)) {pr : P.Prescribed Mp}
    (y : u ∈ timesOf P bg ch.B (decode t) pr) :
    Window P ch Mp t d (project t.q u) := by
  have k := read_time s pr r.valid y
  refine ⟨x,r,a,w,on_tree (frame t) r.valid k y.2.2,?_,?_,?_⟩
  · exact mem_feasible _ _ _ ((time_transfer t.span P.P.sample u).trans y.2.1)
  · exact Coarse.centered_project s t.span (pr:=pr) (iq:=(decode t).iq P)
      (fun e he => (y.1 e he).1)
  exact fun i => Or.inl (y.1 _ (mem_label t.span i)).2

structure TimerAt (q : Branch H) (J : H.coe.Subgraph) (x₀ : H.verts) (root : H.verts → H.verts) where
  atRoot : TreeVolume.Times q → H.verts → ℝ
  meas : Measurable atRoot
  same : Specification.TimeLocal (q:=q) J atRoot x₀
  allowed : ∀ v x, root x = x → atRoot v x = 0 ∨ ∃ i, atRoot v x = max (v i) 0

abbrev Timer (t : Pass bg h₀ H) := TimerAt t.q t.J t.origin (decode t).z

def start (t : Pass bg h₀ H) : Timer t :=
  ⟨fun _ _ => 0,measurable_const,Specification.zero_local,fun _ _ _ => .inl rfl⟩

def atEdge (t : Pass bg h₀ H) (e : Specification.Core t.q t.J) : Timer t :=
  ⟨fun v _ => max (v e.val) 0, Measurable.of_eval (fun _ =>
    (measurable_pi_apply e.val).max measurable_const),Specification.pin_local e,
    fun _ _ _ => .inr ⟨e.val,rfl⟩⟩

abbrev layout (tm : Timer t) (v : TreeVolume.Times t.q) :=
  lay (decode t) t.q.order.moves t.q v (tm.atRoot v)

lemma Window.ready (u : Window P ch Mp t d v₁) (tm : Timer t)
    (s : Stop.Usable P ch C₀ C) (c : Tuned bg ch Mp C₀ A.n) :
    NewtonI.Coordinates.Ready P ch Mp C₀ (decode t) t.q.order.moves (Tree.pad t.q v₁)
      (tm.atRoot v₁) := by
  apply tree_ready (s.toPrefixOK.chosen c u.witness) u.script (frame t) t.origin
    (s.pin _ u.script.valid.1) u.clock
  intro x h
  rcases tm.allowed v₁ x h with e | ⟨i,e⟩
  · rw [e]; exact ⟨le_rfl,P.P.origin⟩
  rw [e]; exact ⟨le_max_right ..,max_le (u.clock.span i).2 P.P.origin⟩

lemma Window.observed (u : Window P ch Mp t d v₁) (tm : Timer t)
    (s : Stop.Usable P ch C₀ C) (c : Tuned bg ch Mp C₀ A.n)
    (bk : P.P.a.a = a)
    {f : ℝ≥0∞} {g₀ : TreeVolume.Config (Ed t.q) → ℝ≥0∞}
    (direct : Set (Ed t.q)) (fit : anchorsFit t.turn direct v₁ (layout tm v₁))
    (dom : ∀ y, MatchesPins t.turn t.origin direct v₁ (layout tm v₁) (rad H (rate bg t.cut)) P y →
      f ≤ g₀ (pack v₁ y)) :
    Observed P ch Mp C₀ (Stop.armPower ch.c) C (decode t) t.q.order.moves (book t d)
      t.turn t.origin direct v₁ (tm.atRoot v₁) a (rate bg t.cut) f g₀ := by
  have r := u.ready tm s c
  refine ⟨⟨r,u.stamp,cover t,fun _ => s.bulk⟩,bk,fit,?_,dom⟩
  intro i hi
  exact edgeException_speed P _ (bridge_not_fast (scheme t) r t.turn hi) ((u.good i).resolve_right (fun h => h.2.2 hi))

lemma Window.identity (u : Window P ch Mp t d v₁) (tm : Timer t)
    (k : Stop.Usable P ch C₀ C) (c : Tuned bg ch Mp C₀ A.n)
    (direct : Set (Ed t.q)) {y : Phases (Ed t.q) × PhasePoint} {s : ℝ} :
    FirstEquality.code t.q s (pack v₁ y) =
      FirstEquality.code t.q s (imageAt P t.turn t.origin direct v₁ (layout tm v₁)) ↔
      MatchesPins t.turn t.origin direct v₁ (layout tm v₁) s P y := by
  have r := u.ready tm k c
  apply identify_at (frame t) u.script (fun i => (r.fits r i).trans (min_le_left ..))
  intro i
  exact ⟨le_max_right ..,max_le (u.clock.span i).2 P.P.origin⟩

end
end NewtonI.Seed



