import CoulombR3.Section3.RetainSplit
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoreGraph Lag FirstEquality
open SimpleGraph.Walk Reduction.Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {p : G.Walk x y} {q : G.Walk y x} {c : G.Walk x x} {n k : ℕ}
    {τ : Sym2 V → ℝ} {d a b : ℝ}

namespace CoreGraph

namespace Ring
variable (l : Ring G)

lemma size : l.rim.card = l.walk.length := rim_size l.cycle
lemma count : l.arcs.card = l.rim.card := cycle_size l.cycle
lemma large : 3 ≤ l.walk.length := l.cycle.three_le_length

def point (i : ℕ) : l.rim := ⟨l.walk.getVert i, List.mem_toFinset.mpr
  (l.walk.getVert_mem_support i)⟩

lemma points (z : l.rim) : ∃ i < l.walk.length, l.point i = z := by
  obtain ⟨i,t,m⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp z.2)
  rcases m.eq_or_lt with rfl|a
  · exact ⟨0,lt_of_lt_of_le (by decide) l.large,Subtype.ext (by
      change l.walk.getVert 0 = z.val; simpa using t)⟩
  exact ⟨i,a,Subtype.ext t⟩

def index (z : l.rim) := (l.points z).choose

lemma index_lt (z : l.rim) : l.index z < l.walk.length := (l.points z).choose_spec.1
lemma point_index (z : l.rim) : l.point (l.index z) = z := (l.points z).choose_spec.2

lemma index_point {i : ℕ} (m : i < l.walk.length) : l.index (l.point i) = i :=
  l.cycle.getVert_injOn' (l.index_lt _) m (congrArg Subtype.val (l.point_index _))

def back (z : l.rim) := l.point (if l.index z = 0 then l.walk.length - 1 else l.index z - 1)

lemma back_step (i : ℕ) (m : i < l.walk.length - 1) :
    l.back (l.point (i+1)) = l.point i := by
  simp [back,l.index_point (show i+1 < l.walk.length by omega)]

lemma back_zero : l.back (l.point 0) = l.point (l.walk.length-1) := by
  simp [back,l.index_point (show 0 < l.walk.length by have := l.large;omega)]

def circ : Circuit l.rim :=
  Spread.revolve l.back l.point l.back_step l.back_zero
    (fun z => ⟨_,Nat.le_sub_one_of_lt (l.index_lt _),l.point_index z⟩)
    (by rw [Fintype.card_coe,l.size];have := l.large;omega)
    (by have := l.large;omega)

def label (i : l.rim) : Sym2 V := s(i.val,(l.circ.pred i).val)

lemma in_arcs (i : l.rim) : l.label i ∈ l.arcs := by
  obtain ⟨k,m,rfl⟩ := l.points i
  change s((l.point k).val,(l.back (l.point k)).val) ∈ l.arcs
  cases k with
  | zero =>
    rw [l.back_zero]
    have a := Spread.link_mem l.walk (show l.walk.length - 1 < l.walk.length by omega)
    rw [Spread.link, Nat.sub_add_cancel m, getVert_length, Sym2.eq_swap] at a
    change s(l.walk.getVert 0,l.walk.getVert (l.walk.length-1)) ∈ l.arcs
    rw [getVert_zero]
    exact a
  | succ k =>
    rw [l.back_step k (by omega), Sym2.eq_swap]
    exact Spread.link_mem l.walk (by omega : k < l.walk.length)

lemma label_inj : Injective l.label := by
  intro i j e
  rcases Sym2.eq_iff.mp e with a|a
  · exact Subtype.ext a.1
  have u : i = l.circ.pred j := Subtype.ext a.1
  have v : l.circ.pred i = j := Subtype.ext a.2
  exact (l.circ.no_return j (by decide : 0 < 2) l.circ.size
    (by rw [iterate_succ_apply,iterate_one,← u,v])).elim

def name : l.rim ≃ l.arcs :=
  Equiv.ofBijective (fun i => ⟨_,l.in_arcs i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => l.label_inj (congrArg Subtype.val h),by
        rw [Fintype.card_coe,Fintype.card_coe,l.count]⟩)

lemma from_label (m : e ∈ l.arcs) : ∃ i, l.label i = e := by
  obtain ⟨i,h⟩ := l.name.surjective ⟨e,m⟩
  exact ⟨i,congrArg Subtype.val h⟩

end Ring
end CoreGraph

end
end CoulombR3.Section3.TwoChords
