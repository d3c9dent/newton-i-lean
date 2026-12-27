import NewtonI.Singles.Plate
import NewtonI.Count.Ranks
import NewtonI.Plain.Chords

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
open Coarse
lemma gate_mass (v : Gate P q i (df bg err) u) (m : Matches bg A A.n)
    (a : Tuned bg ch Mp C₀ A.n) (s : PrefixOK P ch C₀) :
    P.N^zeta bg < P.G.w (physicalEdge P q i) := by
  cases u with
  | none =>
    have r := P.G.fuse_weight P.L (P.sizes s.stop) (P.binary_fuse v)
    exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
      (by rw [Tree.nu_eq s]; exact zeta_nu bg)) r
  | some j =>
    exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
      (by linarith [zeta_nu bg,nu_pos bg])) (heavy_depth m a s v)

lemma visible (v : P.N^zeta bg < P.G.w e)
    (x : H ∈ Pins.underlying (Good P bg h₀ ch.c ch.B (dimer e) (tiltFloor P bg))) :
    Visible P H := by
  obtain ⟨X,h,rfl⟩ := exists_witness_stamp x
  intro f m
  have a := transfer_present X (⊥ : X.1.sub.coe.Subgraph) (w:=P.eventW)
    (t:=P.N^(-4*alpha bg)) (fun j q => by
      by_cases z : j = key e
      · rw [z,edge_weight]
        exact (Real.rpow_le_rpow_of_exponent_le P.one
          (by linarith [alpha_pos bg,zeta_pos bg])).trans v.le
      · exact h.2.2.2.2.1 j ⟨q.1,by simpa [dimer,Timing.key] using z,q.2.2⟩) f m (by simp)
  induction f using Sym2.inductionOn with
  | _ u v =>
    have ne : u.val ≠ v.val := fun t => (show X.1.sub.coe.Adj u v from
      (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp m).1).ne (Subtype.ext t)
    exact ⟨ne,(Real.rpow_le_rpow_of_exponent_le P.one
      (show -alpha0 ≤ -4*alpha bg by linarith [Count.four_alpha bg])).trans
      (a.trans_eq (P.event_pair ne))⟩
 
lemma Zone.visible_chord (w : Zone P ch Mp t d h u x) (m : Matches bg A A.n)
    (a : Tuned bg ch Mp C₀ A.n) (s : PrefixOK P ch C₀)
    {j : Sym2 H.verts} (hj : j ∈ chords t.q) :
    IsPresentChord t.q.tree t.tree (localGraph P H) j :=
  (visible (gate_mass w.check m a s) w.witness).chord t.span t.tree
    (mem_chords.mp hj).1 (mem_chords.mp hj).2

end
end NewtonI.Singles
