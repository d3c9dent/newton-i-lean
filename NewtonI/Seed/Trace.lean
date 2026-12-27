import NewtonI.Seed.Prepare
import CoulombR3.Section3.SeedLocked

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
  {X₀ : Chart A} {j : ℕ} {b η δ : ℝ}
variable {r : ℕ} {M : SimpleGraph H.verts} {L₀ : List (Sym2 H.verts)}
    {V : H.coe.Subgraph} {x : V.verts} {cut : Option (Sym2 V.verts)}
    {ρ : H.verts → H.verts}
open NewtonI.Forest

variable {X₁ K : List (Sym2 H.verts)} {Y : List (Sym2 V.verts)}
    {zi : V.verts → V.verts} {T : Finset (Sym2 H.verts)}
    {π : CoulombR3.Section3.Coordinates.Plan H.verts}
open CoulombR3.Section3.Coordinates.Tree

abbrev logged (P : Trial A) (bg : Background) (r : ℕ) (V : H.coe.Subgraph)
    (M : SimpleGraph H.verts) (x : V.verts) (K X : List (Sym2 H.verts))
    (Y : List (Sym2 V.verts)) (cut : Option (Sym2 V.verts)) (j : ℕ)
    (z : H.verts → H.verts) (zi : V.verts → V.verts) :=
  PairedLog V M x K X Y cut (SyncPin.W P H) (SyncPin.clocks P H) P.N
    (fun t => P.N^(-pinA bg r t)) (fun t => P.N^(pinB bg r t)) (pinA bg r) j z zi

lemma CutOK.present (a : CutOK P V cut) (e) (he : cut = some e) : e ∈ V.coe.edgeSet :=
  (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp (a e he).1).1

lemma ReadySeed.inner (w : ReadySeed P bg err V x cut r M)
    (log : logged P bg r V M x K X₁ Y cut j ρ zi)
    (pat : ScheduledInternal V.coe (inside V M) (SyncPin.W P H ∘ embedEdge V)
      (fun i => P.N^(-pinA bg r i)) (fun i => P.N^(pinB bg r i)) j cut Y)
    (ask : ∀ e, cut = some e → embedEdge V e ∈ removals V X₁ Y ∧
      embedEdge V e ∉ (restoreBridges H.coe (removals V X₁ Y)).edgeSet)
    (v : graphNullity V.coe ≤ 1) : Y.length ≤ graphNullity V.coe := by
  have d := w.data [] id ∅
  refine Specification.inner_length d.split.connected.coe d.split.subgraph
    (fun a b c g h => Subtype.ext (d.main.mt a.val b.val c.val g h)) pat ?_ v
  intro e t
  refine ⟨(w.pr e t).1,fun b => ?_⟩
  have m := log.keep _ b
  rw [leftOver,edgeSet_deleteEdges] at m
  exact m.2 (ask e t).1

lemma ReadySeed.outer (w : ReadySeed P bg err V x cut r M)
    (con : H.Connected)
    (ac : (V.spanningCoe.deleteEdges {e | e ∈ K}).IsAcyclic)
    (log : let D := trim H.coe V.spanningCoe K
           let R := shell V M K
           ∃ S Q, firstPrune D R x.val S Q ∧
             Schedule D R (some (R.connectedComponentMk x.val))
               (priority R (SyncPin.W P H)) (fun i => P.N^(-pinA bg r i))
               (fun i => P.N^(pinB bg r i)) 0 S X₁ j) :
    X₁.length + 2*graphNullity V.coe ≤ 2*graphNullity H.coe := by
  have sub : M.deleteEdges V.edgeSet ≤ M := deleteEdges_le _
  have d := w.data [] id ∅
  refine Specification.outer_length con.coe d.split.connected x (sub.trans d.main.sub)
    (fun a b c f g => d.main.mt a b c (sub f) (sub g)) ?_ K ac log
  intro a b edge mem
  rw [deleteEdges_adj] at edge
  exact edge.2 (d.split.sep _ _ edge.1 mem)

lemma ReadySeed.valid (w : ReadySeed P bg err V x cut r M)
    (log : logged P bg r V M x K X₁ Y cut j ρ zi)
    (sz : (removals V X₁ Y).length ≤ 2*graphNullity H.coe)
    (sub : M ≤ leftOver V X₁ Y) (ac : (leftOver V X₁ Y).IsAcyclic)
    (tree : (restoreBridges H.coe (removals V X₁ Y)).IsTree)
    {z : H.verts → H.verts} (ass : Assignment (leftOver V X₁ Y) z)
    (ec : T.card ≤ (removals V X₁ Y).length * (pinLimits bg).k)
    (eu : (↑T : Set _) ⊆ (leftOver V X₁ Y).edgeSet) :
    PinLedger.Plan.Valid (H:=H) ⟨r,M,removals V X₁ Y,z,T⟩ bg P := by
  have d := w.data [] id ∅
  refine ⟨w.index,w.gap,w.mat,d.main.mt,log.interior.nodup,
    sz.trans_lt (Nat.mul_lt_mul_of_pos_left d.main.rank (by decide)),sub,ac,tree,
    ass,ec,eu,?_,?_⟩
  · intro e he
    refine ⟨PairedLog.inc d log w.pr.present e he,fun a => ?_⟩
    have m := edgeSet_mono sub a
    rw [leftOver,edgeSet_deleteEdges] at m
    exact m.2 he
  intro t
  have nul : graphNullity H.coe = 0 := by
    unfold graphNullity
    rw [t.isAcyclic.ncard_edgeSet_add_card_connectedComponent,Nat.sub_self]
  exact List.length_eq_zero_iff.mp (show (removals V X₁ Y).length = 0 by omega)

end
end NewtonI.Seed
