import NewtonI.Singles.Mass
import NewtonI.Plain.Rent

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
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}
open Coarse
open FirstEquality (power)
variable {Z : Pattern t.q → Set (TreeVolume.Config (Ed t.q))}
variable (panel : Plate ch Mp C₀ C a δ t d h u Q Z)
variable {i : Ed t.q}
include panel
lemma Plate.blocked_by {j : H.verts} {e : Edge A.n} (b : Q.P.tiny e) (h : e.touch j.val) :
    j ∈ blocked t := by
  obtain ⟨_,_,r⟩ := panel.ready.atTime
  obtain ⟨x,y,p,eq⟩ := tiny_adj r b j.property h
  have adj : t.q.order.R.Adj x y := by rw [(frameOf t).pair]; exact p
  have a₀ : (decode t).U.Adj x y := r.script.valid.2.2.2.2.2.2.1 p
  have a : t.q.order.forest.Adj x y := by rw [(frameOf t).forest]; exact a₀
  let i : Ed t.q := ⟨s(x,y),t.sub a⟩
  have m : i ∈ slots t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    panel.ready.tags.1 i adj (by simp)⟩
  refine erase_mem (i:=i) (Finset.mem_union_left _ m) ?_
  have z : j.val ∈ s(x.val,y.val) := by rw [eq]; exact Sym2.mem_iff.mpr h
  exact Sym2.mem_iff.mpr ((Sym2.mem_iff.mp z).imp Subtype.ext Subtype.ext)

lemma Plate.clean (h : ¬erases (blocked t) i.val) :
    Q.P.adjacentBinary (physicalEdge Q t.q i) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro f hf
  obtain ⟨a,b⟩ := Q.P.adjacent_iff.mp hf
  obtain ⟨_,j,hj,ht⟩ := Edge.adj_iff.mp a
  rw [physical_eq Q t.turn,Edge.endpoints] at hj
  rcases hj with rfl|rfl
  · exact h ⟨_,panel.blocked_by b ht,by rw [t.turn.names];simp⟩
  exact h ⟨_,panel.blocked_by b ht,by rw [t.turn.names];simp⟩

lemma Plate.single_stamp (i : Ed t.q) (h : ¬erases (blocked t) i.val) (j : Fin (blockCount A.n)) :
    labelsFee Q ch a δ t i j ≤ (blockCount A.n:ℝ≥0∞)⁻¹ * rent ch a := by
  obtain ⟨_,_,r⟩ := panel.ready.atTime
  have s := Trial_price_sound r.toPrefixOK panel.matched
  rw [panel.ready.back] at s
  have k : i ∉ marksExtra t := mt erase_extra h
  have nt : i ∉ tags t := fun l =>
    k (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩))
  have nl : ¬lost t.q i := fun l =>
    k (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩))
  simp only [labelsFee,Tree.laws,pinLaw,Plain.fees,defaultPrices,planPrice,nt,if_false,
    ordinaryPrice,nl,stencil,no_bonus (panel.clean h)]
  apply (ordinary_stamp s j).trans
  have m := blockCount_pos Q.P.sample
  rw [show constantFee (priceData A bg ch a).R (priceData A bg ch a).T 0 /
      ((blockCount (priceData A bg ch a).N:ℝ)*(priceData A bg ch a).A₀) =
      (blockCount A.n:ℝ)⁻¹ * (constantFee (radius₀ bg h₀) bg.T 0 / ch.A₀) by
        change constantFee (radius₀ bg h₀) A.T 0 / ((blockCount A.n:ℝ)*ch.A₀) = _
        rw [panel.matched.2.1];simp only [div_eq_mul_inv,mul_inv];ring,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos m,ENNReal.ofReal_natCast]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_max_right ..)) _

end
end NewtonI.Singles
