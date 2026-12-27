import NewtonI.Plain.Entry
import NewtonI.Coarse.Pay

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

section
variable {r : CoulombR3.Section3.Coordinates.Range} {Y : Full A.n} (t : Ticket r g Y)

def slots := Finset.univ.filter fun i : Ed t.q => i ∈ tags t

lemma slots_rank : (omitted t.q).card + (slots t).card = g := t.fixed

lemma tag_tax : Coarse.taxes (tags t) id = (slots t).card := rfl
end

abbrev Badge (A : Cover.Family) {r : CoulombR3.Section3.Coordinates.Range}
    {g : ℕ} {Y : Full A.n} (t : Ticket r g Y) :=
  Finset (Ed t.q) × (↥(slots t) → Option ↥A.keys)

variable {t : Entry bg h₀ g H}

def book (t : Entry bg h₀ g H) (d : Badge A t) : FixedLabels (decode t) where
  angular := d.1.image Subtype.val
  keys e := if h : e ∈ t.q.tree.edgeSet then
    if k : (⟨e,h⟩ : Ed t.q) ∈ slots t then
      (d.2 ⟨⟨e,h⟩,k⟩).map Subtype.val else none else none

lemma count_badges (t : Entry bg h₀ g H) :
    Fintype.card (Badge A t) =
      2 ^ Fintype.card (Ed t.q) * (A.keys.card+1) ^ (slots t).card := by
  simp [Badge,Fintype.card_prod,Fintype.card_finset,Fintype.card_fun,Fintype.card_option]

def badgeKey (P : Trial A) (e : PairId A.n) : Option ↥A.keys :=
  if h : P.P.tiny (P.label e) then some ⟨A.key (P.seed (P.label e)),
    A.key_mem (P.P.valid P.init h)⟩ else none

lemma badge_read (P : Trial A) (e : PairId A.n) :
    (badgeKey P e).map Subtype.val = cellLabel P e := by
  unfold badgeKey cellLabel
  split <;> rfl

lemma book_exists (a : Script P bg (decode t) (moves t)) (b : PrefixOK P ch C₀)
    (m : t.F = marks P bg H) : ∃ d : Badge A t, Records P bg (decode t) (book t d) := by
  let d : Badge A t :=
    ⟨Finset.univ.filter (fun i : Ed t.q =>
      P.G.angle (pinParam bg (decode t).i) (edgeOf P H i.val)),
      fun j => badgeKey P (TreeVolume.label t.q j.val)⟩
  have below : (decode t).U ≤ t.q.tree := by rw [← (frameOf t).forest]; exact t.sub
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
    rw [dif_pos h,dif_pos h']
    exact (badge_read P (embedEdge H e)).symm

end
end NewtonI.Plain

