import NewtonI.Seed.Badge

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

variable {I J D₀ : Full A.n} {L : LocalTestParams} {u₀ : ℝ → Prop}
  {X₀ : Chart A} {j : ℕ} {η : ℝ}
variable {r : ℕ} {M : SimpleGraph H.verts} {L₀ : List (Sym2 H.verts)}
    {V : H.coe.Subgraph} {x : V.verts} {cut : Option (Sym2 V.verts)}
    {ρ : H.verts → H.verts}
open NewtonI.Forest

variable {X₁ K : List (Sym2 H.verts)} {Y : List (Sym2 V.verts)}
    {zi : V.verts → V.verts} {T : Finset (Sym2 H.verts)}
    {π : CoulombR3.Section3.Coordinates.Plan H.verts}
open CoulombR3.Section3.Coordinates.Tree

variable {t : Pass bg h₀ H} {D₁ : ℝ} {y : J.verts}
open Specification (Route delta extra inverseTree inflate)

variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}

variable {d : Badge A t} {u : Pins.Times A.n}

/-- Only a retained internal forest edge of an acyclic seed can use a
renewed time. The clock still checks all synchronising paths. -/
def CanRenew (t : Pass bg h₀ H) (j : Ed t.q) : Prop :=
  (∀ {u v}, t.J.Adj u v → t.q.tree.Adj u v) ∧ j.val ∈ t.J.edgeSet ∧ ¬lost t.q j

structure Window (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (t : Pass bg h₀ H) (d : Badge A t)
    (v : TreeVolume.Times t.q) : Prop where
  witness : H ∈ Pins.underlying (Good P bg h₀ ch.c ch.B (subgraph t) (Singles.tiltFloor P bg))
  script : Playback P bg (decode t) t.q.order.moves
  dist : t.F = marks P bg H
  stamp : Records P bg (decode t) (book t d)
  clock : OnTree P bg (decode t) t.q v (baseTrack bg Mp ch.B)
  bins : Stamped t.q P.P.sample (Pins.variationCap ch.B (clockBudget bg Mp)) v
  centered : Coarse.Centered P bg (q:=t.q) v
  good : ∀ i : Ed t.q, v i ∉ pairException P (d2 bg) (TreeVolume.label t.q i) ∨ CanRenew t i

open Pair Weights Passage
section
variable {X₁ : Type} [MeasurableSpace X₁] {R : X₁ → Trial A}
  {s : Settings} {α₀ : Arc.Parameters} {τ : X₁ → ℝ}
variable (b : Stop.Known R s α₀)
include b

lemma playbackB (bg : Background) (p : PinLedger.Plan H) (l : List (Move H.verts)) :
    Known fun x => Playback (R x) bg p l := by
  rcases isEmpty_or_nonempty X₁ with h|h
  · unfold Known;simp [Set.eq_empty_of_isEmpty]
  let z := Classical.choice h
  let G (x : X₁) := Pins.Gap H (R x).pinQ (R x).N (pinLevels bg) p.i ∧
    p.M = pinPairs (R x) H (pinLevels bg (p.i+1))
  let W (x : X₁) (e : Sym2 H.verts) :=
    (R x).eventW (embedEdge H e) ≤ (R x).N^(2*lam bg) ∧
    (R x).G.star ((R x).label (embedEdge H e)) ≤ (R x).N^(-(pinParam bg p.i).a/2)
  let f (x : X₁) : Unit ⊕ TestsOf p ⊕ Sym2 H.verts → Prop :=
    Sum.elim (fun _ => G x) (Sum.elim (flags (R x) bg p) (W x))
  apply Known.bits f
  · rintro (_|j|e)
    · exact (gapB b p bg).both (graphB b p (pinLevels bg (p.i+1)))
    · exact flagsB b bg p j
    exact (Known.le (b.labelW (embedEdge H e)) (measurable_const (a:=(A.n:ℝ)^(2*lam bg)))).both
      (Known.le (startB b ((R z).label (embedEdge H e)))
        (measurable_const (a:=(A.n:ℝ)^(-(pinParam bg p.i).a/2))))
  intro x y h k
  have g := (h (.inl ())).mp ⟨k.valid.2.1,k.valid.2.2.1⟩
  have a := flags_compare (P:=R x) (Q:=R y) (bg:=bg) (p:=p) (fun j => h (.inr (.inl j)))
  refine ⟨?_,manual a k.manual (by rw [Nat.zero_add];exact k.short),k.short,k.sub,?_⟩
  · obtain ⟨hi,_,_,mt,nd,len,sub,ac,st,root,num,mem,rest⟩ := k.valid
    exact ⟨hi,g.1,g.2,mt,nd,len,sub,ac,st,root,num,mem,rest⟩
  intro e m n
  obtain ⟨d,i,j⟩ := k.missing e m n
  exact ⟨d,i,(h (.inr (.inr e))).mp j⟩

lemma windowB (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (t : Pass bg h₀ H) (d : Badge A t) {v : X₁ → TreeVolume.Times t.q} (m : Measurable v) :
    Known fun x => Window (R x) ch Mp t d (v x) := by
  rcases isEmpty_or_nonempty X₁ with h|h
  · unfold Known; simp [Set.eq_empty_of_isEmpty]
  let z := Classical.choice h
  have a := witnessMeas b ch (subgraph t) (Singles.tiltFloor (R z) bg) H
  have r := playbackB b bg (decode t) t.q.order.moves
  have s := marksB b bg H t.F
  have k := recordB b bg (decode t) (book t d)
  have c := onTreeB b bg (decode t) t.q (baseTrack bg Mp ch.B) m
  have c₁ := stampedB m (R z).P.sample (Pins.variationCap ch.B (clockBudget bg Mp))
  have j : Known fun x => Coarse.Centered (R x) bg (q:=t.q) (v x) := by
    apply Known.all
    intro i
    let e := physicalEdge (R z) t.q i
    exact (Known.lt (measurable_const (a:=Coarse.threshold A.n)) (b.weight e)).imp
      (Known.le (((measurable_pi_apply i).comp m).sub (b.minimumTime e)).abs
        ((measurable_const (a:=Predict.slack bg A)).mul (widthB b e)))
  have y := Known.all fun i : Ed t.q =>
    (edgeB b ((R z).label (TreeVolume.label t.q i)) (d2 bg) ((measurable_pi_apply i).comp m)).neg.either
      (Known.const (CanRenew t i))
  exact (a.both (r.both (s.both (k.both (c.both (c₁.both (j.both y))))))).congr fun _ =>
    ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
      fun u => ⟨u.witness,u.script,u.dist,u.stamp,u.clock,u.bins,u.centered,u.good⟩⟩
end

end
end NewtonI.Seed


