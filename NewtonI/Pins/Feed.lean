import NewtonI.Pins.ReadTime

/-! Feed the canonical cycle of a recorded batch into the single-chord
bound. Uniqueness of the forest path identifies the two cycles even
when their weight functions and median times differ. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest
namespace SyncPin
variable {A : Cover.Family} {R S : Trial A} {H : (Complete A.n).Subgraph}
  {C : Finset (Sym2 H.verts)} {e f : Sym2 H.verts} {bg : Background}
  {i j : ℕ} {a t : ℝ}

open PinLedger
local instance (priority := high) pinLiveEq {V : Type} (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)
variable {p : Plan H} {B T : Finset (Live H.coe p.M)}
  {u : PairId A.n → ℝ}

def Cut (p : Plan H) (bg : Background) (R : Trial A) (j : ℕ)
    (B T : Finset (Live H.coe p.M)) :=
  Covers H.coe p.M p.U (clocks R H) (W R H) R.N (pinA bg p.i)
    (pinLimits bg).k p.paths j B T

lemma cycle_to_walk {V : Type} [Fintype V] {D M : SimpleGraph V}
    {K U : Finset (Live D M)} {w : Sym2 V → ℝ}
    (ch : Chords K U w) (x : Live D M) (m : x ∈ K \ U)
    {f : Sym2 V} (ne : f ≠ x.val) (h : f ∈ chordCycle ch x m) :
    f ∈ (chordWalk ch x m).edges :=
  List.mem_toFinset.mp ((Finset.mem_insert.mp h).resolve_left ne)

lemma recorded (pay : Cut p bg R j B T)
    (ready : Ready left right none B j (fun e => W R H e.val)
      (fun t => R.N ^ (-pinA bg p.i t)) (fun t => R.N ^ pinB bg p.i t))
    (ch : Chords B T (W R H)) (x : Live H.coe p.M) (m : x ∈ B \ T) :
    Chord R H (chordCycle ch x m) x.val (pinA bg p.i j) ∧
      (chordCycle ch x m).card ≤ (pinLimits bg).k ∧
      (chordCycle ch x m).erase x.val ⊆ p.paths := by
  obtain ⟨bd,inside⟩ := pay.2 ch
  obtain ⟨me,cy,wt,sp,sz⟩ := bd x m
  refine ⟨⟨me,cy,ready.1 _ (Finset.mem_sdiff.mp m).1,?_,sp⟩,sz,?_⟩
  · intro f hf
    by_cases eq : f = x.val
    · rw [eq]
    exact (wt f hf eq).2.2
  · intro f hf
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hf
    exact inside x m f (cycle_to_walk ch x m ne h)

lemma cycle_same {V : Type} [Fintype V] {D M : SimpleGraph V}
    {K U : Finset (Live D M)} {w w' : Sym2 V → ℝ}
    (ac : (liftGraph U).IsAcyclic)
    (ch : Chords K U w) (ch' : Chords K U w')
    (x : Live D M) (m : x ∈ K \ U) :
    chordCycle ch x m = chordCycle ch' x m := by
  let p := chordWalk ch x m
  let q := chordWalk ch' x m
  let a := p.transfer (liftGraph U) (fun f h => ((chordWalk_spec ch x m).2 f h).1)
  let b := q.transfer (liftGraph U) (fun f h => ((chordWalk_spec ch' x m).2 f h).1)
  have ha : a.IsPath := by
    have h := (chordWalk_spec ch x m).1.isPath_tail
    rw [Walk.tail_cons] at h
    rw [Walk.isPath_def, Walk.support_transfer]
    simpa [p, q] using h.support_nodup
  have hb : b.IsPath := by
    have h := (chordWalk_spec ch' x m).1.isPath_tail
    rw [Walk.tail_cons] at h
    rw [Walk.isPath_def, Walk.support_transfer]
    simpa [p, q] using h.support_nodup
  letI : Subsingleton ((liftGraph U).Path (ends x.val).2 (ends x.val).1) :=
    ac.subsingleton_path _ _
  have eq : a = b := congrArg Subtype.val (Subsingleton.elim
    (⟨a,ha⟩ : (liftGraph U).Path (ends x.val).2 (ends x.val).1) ⟨b,hb⟩)
  have edges := congrArg (fun z : (liftGraph U).Walk (ends x.val).2 (ends x.val).1 =>
    z.edges) eq
  simp only [a,b,Walk.edges_transfer] at edges
  unfold chordCycle
  rw [show (chordWalk ch x m).edges = (chordWalk ch' x m).edges from edges]

lemma not_in_pair (v : p.Valid bg R)
    (h : R.N ^ (-(1/3:ℝ)+pinLevels bg (p.i+1)) < R.pinQ (embedEdge H f)) :
    f ∉ p.M.edgeSet := by
  rw [v.2.2.1]
  induction f using Sym2.inductionOn with
  | _ x y => exact fun ha => h.not_ge ha.2.2

end SyncPin
end
end NewtonI.Physical
