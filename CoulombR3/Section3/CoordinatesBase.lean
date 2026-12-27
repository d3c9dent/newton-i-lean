import CoulombR3.Section3.CoordinatesFrame
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


def edges {I : Type} [Fintype I] (D : SimpleGraph I) := (Set.toFinite D.edgeSet).toFinset
@[simp] lemma edges_iff {I : Type} [Fintype I] {D : SimpleGraph I} {e : Sym2 I} :
    e ∈ edges D ↔ e ∈ D.edgeSet := Set.Finite.mem_toFinset _

open Sync Reduction.Blocks PinMoment
variable {P Q : GroupSystem n} {V : Set (Fin n)}
namespace Twin
variable (T : Twin P Q) {t : Seg (duration P Q)}
  {M : SimpleGraph V} {L : Layout V} {d : V → ℕ}

def base (S : Finset (Sym2 V)) := T.frame V + boost (T.wall V + T.pile S)
def ref (M : SimpleGraph V) := T.base (edges M)

lemma base_val (S : Finset (Sym2 V)) (x : State n) (i : V) :
    T.base S t x i = ((x i).2,T.wall V i t x + T.pile S i t x) := by
  change (T.frame V t x + boost (T.wall V + T.pile S) t x) i = _
  rw [Pi.add_apply,boost_on,T.free V t x i,Prod.mk_add_mk,add_zero,zero_add]; rfl

lemma base_out (S : Finset (Sym2 V)) {j : Fin n} (h : j ∉ V) (x : State n) :
    T.base S t x j = T.whole t x j := by
  change (T.frame V t x + boost (T.wall V + T.pile S) t x) j = _
  rw [Pi.add_apply,boost_off _ _ _ h,T.frame_out h,add_zero]

lemma base_dynamic (S : Finset (Sym2 V)) : Dynamic (T.base S) := by
  simpa [base,stage] using (T.frame_dynamic V).stage (T.wall V + T.pile S) 1

lemma extend (S R : Finset (Sym2 V)) (h : Disjoint S R) :
    T.base (S ∪ R) = T.base S + boost (T.pile R) := by
  rw [base,base,T.pile_union S R h,← add_assoc,add_boost,← add_assoc]

lemma internal (M : SimpleGraph V) : Internal M (T.wall V + T.pile (edges M)) := by
  intro i s x h
  change T.wall V i s x + T.pile (edges M) i s x = _
  rw [T.wall_val,T.pile_val,h i .rfl]
  simp only [map_zero,Finset.sum_const_zero,zero_add]
  apply Finset.sum_eq_zero
  intro j _
  split
  · next m =>
    have r : M.Adj i j := edges_iff.mp m
    change T.block i j s (pos i x - pos j x) = 0
    rw [h i .rfl,h j r.reachable,sub_zero,map_zero]
  rfl

lemma isolated (M : SimpleGraph V) : Separate M (T.ref M) := by
  simpa [ref,base,stage] using (T.internal M).separate (T.free V) 1

lemma ref_det (o : L.Rooted M d) (fit : L.Fits (duration P Q)) :
    |(L.matrix T.ha (T.ref M)).det| = 1 :=
  o.det fit T.ha (T.free V) (T.internal M) rfl

lemma ref_reg (o : L.Rooted M d) (fit : L.Fits (duration P Q)) :
    (L.matrix T.ha (T.ref M)).det ≠ 0 :=
  abs_pos.mp ((T.ref_det o fit).symm ▸ zero_lt_one)

lemma full_rows (V : Set (Fin n)) :
    T.allRows V = T.wall V + T.pile (edges (⊤ : SimpleGraph V)) + T.feedback V := by
  funext i
  ext s x : 2
  change T.allRows V i s x = T.wall V i s x + T.pile _ i s x + T.feedback V i s x
  rw [T.allRows_val,T.wall_val,T.feedback_val,T.pile_val,add_right_comm]
  rw [← Finset.sum_add_distrib,← Finset.sum_filter_add_sum_filter_not _ (fun j => j ∈ V),
    Finset.sum_subtype _ (p:=fun j => j ∈ V) (by simp)]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    change T.block i j s (pos i x - pos j x) = _
    rw [map_sub,sub_eq_add_neg]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j; simp [diff]
  simp [h]

lemma full_eq (V : Set (Fin n)) : T.whole = T.base (edges (⊤ : SimpleGraph V)) + boost (T.feedback V) := by
  rw [base,frame,T.full_rows,add_boost]
  abel
end Twin

end
end CoulombR3.Section3.Coordinates
