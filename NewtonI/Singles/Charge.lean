import NewtonI.Singles.Scalar

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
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
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}
def byTicket (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (u : Levels A.n)
    (t : Entry bg h₀ g H) :=
  ∑ d : Badge A t, ∑ h : Ed t.q, due P ch Mp t d h u

def byGraph (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (u : Levels A.n)
    (g : ℕ) (H : Full A.n) :=
  ∑ t : Entry bg h₀ g H, byTicket P ch Mp u t

def allGrades (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (u : Levels A.n)
    (H : Full A.n) := ∑ g ∈ Finset.range (Gcut bg), byGraph P ch Mp u g H

lemma one_term {ι : Type} [Fintype ι] (f : ι → ℝ≥0∞) (i : ι) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (f:=f) (fun _ _ => bot_le) (Finset.mem_univ i)

lemma due_le (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (u : Levels A.n)
    (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) :
    due P ch Mp t d h u ≤ allGrades P ch Mp u H := by
  apply (one_term (fun i => due P ch Mp t d i u) h).trans
  apply (one_term (fun d => ∑ i, due P ch Mp t d i u) d).trans
  apply (one_term (fun a : Entry bg h₀ g H => byTicket P ch Mp u a) t).trans
  exact Finset.single_le_sum (f:=fun j => byGraph P ch Mp u j H) (fun _ _ => bot_le)
    (Finset.mem_range.mpr (show g < Gcut bg from t.small))

lemma contains (x : H ∈ Pins.underlying (Good P bg h₀ ch.c ch.B (dimer e) (tiltFloor P bg))) :
    key e ∈ H.edgeSet := by
  obtain ⟨J,b,rfl⟩ := exists_witness_stamp x
  exact dimer_mem.mp b.1

lemma entry_paid (s : Stop.Usable P ch C₀ C) (a : Tuned bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (v : Hit P ch e u)
    (x : H ∈ Pins.underlying (Good P bg h₀ ch.c ch.B (dimer e) (tiltFloor P bg)))
    (r : Script P bg p l) :
    ENNReal.ofReal (entryCost P bg h₀ Mp ch.B e u p) ≤
      ENNReal.ofReal (normal P bg err e u) * allGrades P ch Mp u H := by
  let g := Pins.rankH (P.marked (nu bg)) H
  have b := s.toPrefixOK
  obtain ⟨t,rfl,rfl,j⟩ := entry_of (g:=g) r (b.chosen a x) rfl
  obtain ⟨h,k,w⟩ := v.exists_index b m a r (frameOf t) (contains x)
  obtain ⟨d,pay⟩ := book_exists r b j
  have y := (a.times rfl m P b.choice).1 b.stop _ r.valid.1
  exact (converted s.stop v b r w rfl (fun _ z => in_zone s.stop v x r j y pay k w z)).trans
    (mul_le_mul_right (due_le P ch Mp u t d h) _)

end
end NewtonI.Singles
