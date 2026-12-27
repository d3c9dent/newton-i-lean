import NewtonI.Seed.Start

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

structure Cycle (P : Trial A) (bg : Background) (I : Full A.n)
    (S : Finset (PairId A.n)) (k : ℕ) (a b : ℝ) : Prop where
  params : Numbers bg k a b
  cycle : loopSet ⊤ S
  subset : (↑S : Set _) ⊆ I.edgeSet
  ne : S.Nonempty
  span : P.N^(-2*a) ≤ P.span S * cycleMinWeight P.eventW S ne
  size : I.edgeSet.ncard ≤ k
  floor : ∀ e ∈ I.edgeSet, P.N^(-a) ≤ P.eventW e
  tests : ((↑S : Set _) = I.edgeSet ∧ ∀ e ∈ S, P.N^b ≤ P.eventW e) ∨
    2 ≤ graphNullity I.coe

lemma Cycle.loss_le {S : Finset (PairId A.n)} (s : Cycle P bg I S k a b) :
    loss P.N P.eventW I ≤ alpha bg := by
  have l := sparse_loss P.G.N_one s.params.range.1.le (w:=P.eventW) (edges I)
    (fun e he => s.floor e (by simpa [Reduction.edges] using he)) (m:=k)
    ((Finset.card_filter_le ..).trans ((card_edges I).le.trans s.size))
  rw [mul_comm] at l
  exact l.trans s.params.range.2.2.2.2

lemma cycle_start (v : Numbers bg k a b) (w : Stop.CycleHit P k a b) :
    ∃ I S, InitialGraph P bg I ∧ Cycle P bg I S k a b := by
  obtain ⟨ha,hb,_,hk,hak⟩ := v.range
  have build (J : Full A.n) (c : J.Connected) (sz : J.edgeSet.ncard ≤ k)
      (lo : ∀ e ∈ J.edgeSet, P.N^(-a) ≤ P.eventW e) : InitialGraph P bg J :=
    ⟨c,fun e _ => P.event_pos e,by omega,
      cycle_loss P.G.N_one ha.le (hak.trans (Count.small_alpha bg)) sz lo⟩
  obtain ⟨S,loop,ne,span,h⟩ := w
  have pay : P.N^(-2*a) ≤ P.span S * cycleMinWeight P.eventW S ne := by
    rw [Trial.span,Sync.span_diam _ P.event_mono S ne]
    exact span
  rcases h with ⟨sz,large⟩|⟨U,c,sz,more,sub,lo⟩
  · obtain ⟨x,p,cyc,ps⟩ := loop
    have eq : (↑S : Set _) = p.toSubgraph.edgeSet := by
      ext; simp [ps,Walk.edgeSet]
    have bound : p.toSubgraph.edgeSet.ncard ≤ k := by
      rw [←eq,Set.ncard_coe_finset];exact sz
    have low : ∀ e ∈ p.toSubgraph.edgeSet, P.N^(-a) ≤ P.eventW e := fun e he =>
      (Real.rpow_le_rpow_of_exponent_le P.one (by linarith : -a ≤ b)).trans (large e (eq.ge he))
    exact ⟨_,_,build _ p.toSubgraph_connected bound low,v,⟨x,p,cyc,ps⟩,eq.le,ne,pay,bound,low,
      .inl ⟨eq,large⟩⟩
  exact ⟨U,S,build U c sz lo,v,loop,sub,ne,pay,sz,lo,.inr more⟩

end
end NewtonI.Seed

