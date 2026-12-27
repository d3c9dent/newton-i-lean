import NewtonI.Seed.Playback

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

variable {t : Pass bg h₀ H} {D₁ : ℝ} {y : J.verts}
open Specification (Route delta extra inverseTree inflate)

variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}

def tags (t : Pass bg h₀ H) := {i : Ed t.q | discounted t.F t.q ∅ i}
def slots (t : Pass bg h₀ H) := Finset.univ.filter fun i : Ed t.q => i ∈ tags t
lemma slots_rank (t : Pass bg h₀ H) :
    (omitted t.q).card + (slots t).card < Gcut bg := t.small

abbrev Badge (A : Cover.Family) {H : Full A.n} (t : Pass bg h₀ H) :=
  Finset (Ed t.q) × (↥(slots t) → Option ↥A.keys)

lemma scheme (t : Pass bg h₀ H) :
    Scheme bg h₀ (decode t) t.q t.origin (rate bg t.cut) := by
  refine ⟨frame t,t.sound,t.tree,t.isRoot,rate_band bg t.cut,?_⟩
  intro h
  have g : t.cut ≠ none := fun e => h (by rw [t.middle,e];rfl)
  simp [rate,Option.isSome_iff_ne_none.mpr g]

lemma pair_tagged (a : Playback P bg (decode t) t.q.order.moves) (b : PrefixOK P ch C₀)
    (m : t.F = marks P bg H) {i : Ed t.q} (h : i.val ∈ t.q.order.R.edgeSet) : i ∈ tags t := by
  have f := frame t
  rw [f.pair] at h
  have h₁ := a.valid.2.2.2.2.2.2.1
  have y : i.val ∈ t.q.order.forest.edgeSet := by rw [f.forest]; exact edgeSet_mono h₁ h
  have u : P.G.fuse P.L (P.label (embedEdge H i.val)) := by
    have mt := a.valid.2.2.1
    rw [mt] at h
    revert h
    generalize i.val = e
    induction e using Sym2.inductionOn with
    | _ x y => exact pinPairs_fuse P bg h₀ b.choice H (decode t).i x y
  refine ⟨not_not.mpr y,?_,notMem_empty _⟩
  unfold tagged
  rw [m]
  have hl := mem_label t.span i
  refine ⟨hl,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
  · exact (Trial.Complete _).not_isDiag_of_mem_edgeSet (H.edgeSet_subset hl)
  · have d : P.L.nu = nu bg := by rw [Trial.L,b.choice]; rfl
    rw [← d]
    exact u

lemma tag_valid (a : Playback P bg (decode t) t.q.order.moves) (b : PrefixOK P ch C₀)
    (m : t.F = marks P bg H) : ValidTag t.q P ∅ (tags t) := by
  refine ⟨fun _ h _ => pair_tagged a b m h,fun i h => marked_fused b ?_⟩
  have u := h.2.1
  rw [tagged,m] at u
  exact u.2

def book (t : Pass bg h₀ H) (d : Badge A t) : FixedLabels (decode t) where
  angular := d.1.image Subtype.val
  keys e := if h : e ∈ t.q.tree.edgeSet then
    if k : (⟨e,h⟩ : Ed t.q) ∈ slots t then
      (d.2 ⟨⟨e,h⟩,k⟩).map Subtype.val else none else none

lemma count_badges (t : Pass bg h₀ H) :
    Fintype.card (Badge A t) =
      2 ^ Fintype.card (Ed t.q) * (A.keys.card+1) ^ (slots t).card := by
  simp [Badge,Fintype.card_prod,Fintype.card_finset,Fintype.card_fun,Fintype.card_option]

lemma book_exists (a : Playback P bg (decode t) t.q.order.moves) (b : PrefixOK P ch C₀)
    (m : t.F = marks P bg H) : ∃ d : Badge A t, Records P bg (decode t) (book t d) := by
  let d : Badge A t :=
    ⟨Finset.univ.filter (fun i : Ed t.q =>
      P.G.angle (pinParam bg (decode t).i) (edgeOf P H i.val)),
      fun j => badgeKey P (TreeVolume.label t.q j.val)⟩
  have below : (decode t).U ≤ t.q.tree := by rw [← (frame t).forest]; exact t.sub
  refine ⟨d,?_,?_⟩
  · intro e he
    have h : e ∈ (decode t).U.edgeSet := Set.Finite.mem_toFinset _ |>.mp (Finset.mem_sdiff.mp he).1
    constructor
    · intro u
      exact Finset.mem_image.mpr ⟨⟨e,edgeSet_mono below h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩,rfl⟩
    · intro u
      obtain ⟨i,w,rfl⟩ := Finset.mem_image.mp u
      exact (Finset.mem_filter.mp w).2
  · intro e he
    have h := edgeSet_mono (a.valid.2.2.2.2.2.2.1.trans below) he
    have h' : (⟨e,h⟩ : Ed t.q) ∈ slots t :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,pair_tagged a b m (i:=⟨e,h⟩) he⟩
    dsimp only [book]
    rw [dite_eq_left h,dite_eq_left h']
    exact (badge_read P (embedEdge H e)).symm

end
end NewtonI.Seed
