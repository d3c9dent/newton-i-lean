import NewtonI.Seed.Exterior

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
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)} {b : ℝ≥0∞}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

variable {direct : Set (Ed t.q)}
lemma Picture.root (r : Picture P ch Mp C₀ C a t d r tm z direct)
    (cal : Calibrated ch Mp C₀ a A.n) (m : Physical.Matches bg A A.n) :
    z.2 ∈ box bg h₀ C₀ A.n := by
  let w := r.seen.ready
  have e : z.2 = P.P.z (dial tm z.1) t.origin := r.seen.eq.root
  rw [e]
  obtain ⟨u,v⟩ := rootrange r.us.toPrefixOK m cal.cut (observe_light cal.speed r.us.toPrefixOK)
    (show dial tm z.1 ∈ P.P.J from
      ⟨le_max_right ..,((w.fits w) t.origin).trans (min_le_left ..)⟩) t.origin
  refine ⟨Metric.mem_closedBall.mpr ?_,Metric.mem_closedBall.mpr ?_⟩
  · rw [dist_zero_right]
    exact u.trans (le_abs_self _)
  · rw [dist_zero_right]
    exact v.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg P.nn.le _))

def marksExtra (t : Pass bg h₀ H) :=
  slots t ∪ (Finset.univ.filter (lost t.q))

def blocked (t : Pass bg h₀ H) :=
  (marksExtra t).image t.turn.child ∪ (marksExtra t).image t.turn.father

lemma blocked_card (t : Pass bg h₀ H) : (blocked t).card ≤ 6 * Gcut bg := by
  have b : bridges t.q ≤ 2 * Gcut bg := t.bridges
  have a := slots_rank t
  have e : (marksExtra t).card ≤ (slots t).card + bridges t.q := Finset.card_union_le ..
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add Finset.card_image_le
    Finset.card_image_le).trans (by omega))

variable {i₀ : Ed t.q}

lemma erase_mem (h : i₀ ∈ marksExtra t) {z : H.verts} (m : z ∈ i₀.val) :
    z ∈ blocked t := by
  rw [t.turn.names] at m
  rcases Sym2.mem_iff.mp m with rfl|rfl
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

lemma erase_extra (h : i₀ ∈ marksExtra t) : erases (blocked t) i₀.val := by
  have k : t.turn.child i₀ ∈ i₀.val := by rw [t.turn.names];simp
  exact ⟨_,erase_mem h k,k⟩

variable (u : Model ch Mp C₀ C a t d r tm Q Z direct)
include u

lemma Model.blocked_by {j : H.verts} {e : Edge A.n} (b : Q.P.tiny e) (h : e.touch j.val) :
    j ∈ blocked t := by
  obtain ⟨_,_,r⟩ := u.price.atTime
  obtain ⟨x,y,p,eq⟩ := tiny_adj r b j.property h
  have adj : t.q.order.R.Adj x y := by rw [(frame t).pair]; exact p
  have a₀ : (decode t).U.Adj x y := r.script.valid.2.2.2.2.2.2.1 p
  have a : t.q.order.forest.Adj x y := by rw [(frame t).forest]; exact a₀
  let i : Ed t.q := ⟨s(x,y),t.sub a⟩
  obtain ⟨_,reg⟩ := u.reg
  have m : i ∈ slots t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    pair_tagged reg.script r.toPrefixOK reg.dist adj⟩
  refine erase_mem (i₀:=i) (Finset.mem_union_left _ m) ?_
  have z : j.val ∈ s(x.val,y.val) := by rw [eq]; exact Sym2.mem_iff.mpr h
  exact Sym2.mem_iff.mpr ((Sym2.mem_iff.mp z).imp Subtype.ext Subtype.ext)

lemma Model.clean (h : ¬erases (blocked t) i₀.val) :
    Q.P.adjacentBinary (physicalEdge Q t.q i₀) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro f hf
  obtain ⟨a,b⟩ := Q.P.adjacent_iff.mp hf
  obtain ⟨_,j,hj,ht⟩ := Edge.adj_iff.mp a
  rw [physical_eq Q t.turn,Edge.endpoints] at hj
  rcases hj with rfl|rfl
  · exact h ⟨_,u.blocked_by b ht,by rw [t.turn.names];simp⟩
  exact h ⟨_,u.blocked_by b ht,by rw [t.turn.names];simp⟩

end
end NewtonI.Seed

