import NewtonI.Plain.Picture
import CoulombR3.Section3.PlainCycles

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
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

open Coarse
variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}

def Visible (P : Trial A) (H : Full A.n) :=
  ∀ e ∈ cyclic H.coe, e ∈ (localGraph P H).edgeSet

lemma visible (x : H ∈ Pins.underlying (Good P bg h₀ ch.c ch.B ⊥ (floorAt bg A.n h₀))) :
    Visible P H := by
  obtain ⟨X,h,rfl⟩ := exists_witness_stamp x
  intro e m
  have a := transfer_present X (⊥ : X.1.sub.coe.Subgraph) (w:=P.eventW)
    (t:=P.N^(-4/(Kstar bg:ℝ))) (fun j q => h.2.2.2.2.1 j ⟨q.1,by simp,q.2.2⟩) e m (by simp)
  induction e using Sym2.inductionOn with
  | _ u v =>
    have ne : u.val ≠ v.val := fun t => (show X.1.sub.coe.Adj u v from
      (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp m).1).ne (Subtype.ext t)
    exact ⟨ne,(Real.rpow_le_rpow_of_exponent_le P.one
      (show -alpha0 ≤ -4/(Kstar bg:ℝ) by rw [neg_div]; linarith [(Kstar_large bg).2])).trans
      (a.trans_eq (P.event_pair ne))⟩

lemma Visible.chord (h : Visible P H) (s : q.tree ≤ H.coe) (tree : q.tree.IsTree)
    {e : Sym2 H.verts} (m : e ∈ H.coe.edgeSet) (no : e ∉ q.tree.edgeSet) :
    IsPresentChord q.tree tree (localGraph P H) e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have b : H.coe.Adj u v := m
    obtain ⟨a,g⟩ := chord_loop s tree b no
    refine ⟨u,v,rfl,b.ne,no,h _ a,?_⟩
    have l := walk_support_isChain (localGraph P H) ((treePath q.tree tree u v).transfer _
      (fun e m => h _ (g e m)))
    rwa [Walk.support_transfer] at l

variable {x : TreeVolume.Times t.q}
lemma Region.visible_chord (u : Region P ch Mp ⊥ (floorAt bg A.n h₀) t d x)
    {e : Sym2 H.verts} (m : e ∈ chords t.q) :
    IsPresentChord t.q.tree t.tree (localGraph P H) e :=
  (visible u.witness).chord t.span t.tree (mem_chords.mp m).1 (mem_chords.mp m).2

lemma Region.one (u : Region P ch Mp ⊥ (floorAt bg A.n h₀) t d x)
    (h : 0 < (omitted t.q).card) : OneTest bg t.turn t.tree P x := by
  obtain ⟨e,m⟩ := Finset.card_pos.mp (h.trans_eq (card_chords t.q).symm)
  induction e using Sym2.inductionOn with
  | _ y z =>
    have test := u.visible_chord m
    exact ⟨y,z,(mem_chords.mp m).1,(mem_chords.mp m).2,live_edge test,
      fun _ => cycle_checked t.turn x test (fun i _ => edgeException_point _ _ (u.good i))⟩

lemma Region.many (u : Region P ch Mp ⊥ (floorAt bg A.n h₀) t d x)
    (f : Fan.Bound P.w (fanM bg)) (h : packK (2*rStar) (fanM bg) ≤ (omitted t.q).card) :
    Several P bg t.tree x rStar (fanM bg) :=
  ⟨f,chords t.q,fun _ m => edges_iff.mpr (mem_chords.mp m).1,h.trans_eq (card_chords t.q).symm,
    fun _ m => u.visible_chord m,fun _ _ _ _ j _ => edgeException_point _ _ (u.good j)⟩

end
end NewtonI.Plain
