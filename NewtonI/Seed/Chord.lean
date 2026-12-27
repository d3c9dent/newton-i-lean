import NewtonI.Seed.Picture
import NewtonI.Plain.Chords
import NewtonI.Count.Ranks
import CoulombR3.Section3.SeedCord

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
variable {y : Sample A.n} {U : Set (Pins.Times A.n)} {b : ℝ≥0∞}
variable {r : Bid A t.q} {tm : Timer t}

open NewtonI.Coarse
def Lit (P : Trial A) (V : H.coe.Subgraph) :=
  ∀ e ∈ cyclic H.coe, e ∉ V.edgeSet → e ∈ (localGraph P H).edgeSet

lemma lit {V : H.coe.Subgraph} (x : H ∈ retained P ch (V.map H.hom)) :
    Lit P V := by
  obtain ⟨X,h,rfl⟩ := exists_witness_stamp x
  have v := transfer_present X V (w:=P.eventW) (t:=P.N^(-4*alpha bg))
    (fun j q => h.2.2.2.2.1 j q)
  intro e m b
  have f := v e m b
  induction e using Sym2.inductionOn with
  | _ u z =>
    have ne : u.val ≠ z.val := fun t => (show X.1.sub.coe.Adj u z from
      (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp m).1).ne (Subtype.ext t)
    exact ⟨ne,(Real.rpow_le_rpow_of_exponent_le P.one
      (show -alpha0 ≤ -4*alpha bg by linarith only [Count.four_alpha bg])).trans
      (f.trans_eq (P.event_pair ne))⟩

lemma Window.chord (u₁ : Window P ch Mp t d v₁) (gr : Coarse.Grown P t.J)
    (z : 0 < (extra t.q t.J).card) : ExteriorTest t.J bg t.turn t.tree P v₁ := by
  have l := lit u₁.witness
  have span := t.span
  have held := t.held
  have tree := t.tree
  obtain ⟨e,a,b⟩ := Specification.delta_chord z
  obtain ⟨m,no⟩ := mem_chords.mp a
  induction e using Sym2.inductionOn with
  | _ u y =>
    have m : H.coe.Adj u y := m
    have no : ¬t.q.tree.Adj u y := no
    obtain ⟨c,k⟩ := chord_loop span tree m no
    refine ⟨gr,u,y,⟨m,no,(l _ c b).2,?_⟩,b⟩
    intro lt j path
    have g : j.val ∉ t.J.edgeSet := by
      intro h
      have p := treePath_isPath t.q.tree tree u y
      let : DecidableEq H.verts := fun a b => Classical.propDecidable (a=b)
      have v := held.long _ _ m.symm (fun t => no t.symm)
        (fun a => b (Sym2.eq_swap ▸ a)) _ p ⟨_,path,h⟩
      apply lt.not_ge
      apply (v.trans (Finset.card_le_card Finset.sdiff_subset)).trans
      exact (List.toFinset_card_le _).trans_eq (by rw [Walk.length_edges,treePath_length])
    have seen := l _ (k _ path) g
    rw [t.turn.names] at seen
    exact ⟨seen.2, edgeException_point _ _ ((u₁.good j).resolve_right (fun a => g a.2.1))⟩

end
end NewtonI.Seed

