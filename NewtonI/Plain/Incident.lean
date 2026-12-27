import NewtonI.Plain.Model
import NewtonI.Plain.Spread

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

variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}
variable {δ : ℝ} {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)

def marksExtra (t : Entry bg h₀ g H) :=
  slots t ∪ (Finset.univ.filter (lost t.q))

def blocked (t : Entry bg h₀ g H) :=
  (marksExtra t).image t.turn.child ∪ (marksExtra t).image t.turn.father

lemma blocked_card (t : Entry bg h₀ g H) : (blocked t).card ≤ 6 * Gcut bg := by
  have s : g < Gcut bg := t.small
  have b : bridges t.q ≤ 2 * Gcut bg := t.bridges
  have a := slots_rank t
  have e : (marksExtra t).card ≤ (slots t).card + bridges t.q := Finset.card_union_le ..
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add Finset.card_image_le
    Finset.card_image_le).trans (by omega))

variable {i : Ed t.q}

lemma erase_mem (h : i ∈ marksExtra t) {z : H.verts} (m : z ∈ i.val) :
    z ∈ blocked t := by
  rw [t.turn.names] at m
  rcases Sym2.mem_iff.mp m with rfl|rfl
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

lemma erase_extra (h : i ∈ marksExtra t) : erases (blocked t) i.val := by
  have k : t.turn.child i ∈ i.val := by rw [t.turn.names];simp
  exact ⟨_,erase_mem h k,k⟩

variable (u : Model ch Mp C₀ C a δ t d Q Z)
include u

lemma Model.blocked_by {j : H.verts} {e : Edge A.n} (b : Q.P.tiny e) (h : e.touch j.val) :
    j ∈ blocked t := by
  obtain ⟨_,_,r⟩ := u.price.atTime
  obtain ⟨x,y,p,eq⟩ := tiny_adj r b j.property h
  have adj : t.q.order.R.Adj x y := by rw [(frameOf t).pair]; exact p
  have a₀ : (decode t).U.Adj x y := r.script.valid.2.2.2.2.2.2.1 p
  have a : t.q.order.forest.Adj x y := by rw [(frameOf t).forest]; exact a₀
  let i : Ed t.q := ⟨s(x,y),t.sub a⟩
  have m : i ∈ slots t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    u.price.tags.1 i adj (by simp)⟩
  refine erase_mem (i:=i) (Finset.mem_union_left _ m) ?_
  have z : j.val ∈ s(x.val,y.val) := by rw [eq]; exact Sym2.mem_iff.mpr h
  exact Sym2.mem_iff.mpr ((Sym2.mem_iff.mp z).imp Subtype.ext Subtype.ext)

lemma Model.clean (h : ¬erases (blocked t) i.val) :
    Q.P.adjacentBinary (physicalEdge Q t.q i) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro f hf
  obtain ⟨a,b⟩ := Q.P.adjacent_iff.mp hf
  obtain ⟨_,j,hj,ht⟩ := Edge.adj_iff.mp a
  rw [physical_eq Q t.turn,Edge.endpoints] at hj
  rcases hj with rfl|rfl
  · exact h ⟨_,u.blocked_by b ht,by rw [t.turn.names];simp⟩
  exact h ⟨_,u.blocked_by b ht,by rw [t.turn.names];simp⟩

end
end NewtonI.Plain
