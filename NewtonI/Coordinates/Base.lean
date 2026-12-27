import NewtonI.Coordinates.Twin
/-! Reference determinant for the attractive system. Adapted from CoordinatesEdges,
CoordinatesFrame and CoordinatesBase, with the Newton kernel on both trajectories. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {x y : State n} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

namespace Twin
variable (T : Twin P Q) {t : Seg (P.commonTime Q)}
  {M : SimpleGraph V} {L : Layout V} {d : V → ℕ}

def pile (S : Finset (Sym2 V)) := ∑ e ∈ S, T.term e

lemma pile_acc (S : Finset (Sym2 V)) : Accelerations (T.pile S) := by
  intro i t v
  rw [pile,sum_eval]
  exact Finset.sum_eq_zero (fun e _ => T.term_acc e i t v)

lemma term_left (i j : V) (x : State A.n) :
    T.term s(i,j) i t x = T.block i j t (CoulombR3.Section2.Particles.diff x i j) := by
  rw [T.term_mk,pair_val]
  by_cases h : i = j
  · subst j; simp [CoulombR3.Section2.Particles.diff]
  simp [h]

lemma term_other {i : V} {e : Sym2 V} (h : ∀ j, s(i,j) ≠ e) (x : State A.n) :
    T.term e i t x = 0 := by
  induction e using Sym2.inductionOn with
  | _ p q =>
    have a : i ≠ p := by rintro rfl; exact h q rfl
    have b : i ≠ q := by rintro rfl; exact h p Sym2.eq_swap
    simp [T.term_mk,pair_val,a,b]

lemma term_row (i : V) (e : Sym2 V) (x : State A.n) :
    T.term e i t x = ∑ j : V, if s(i,j) = e then T.block i j t (CoulombR3.Section2.Particles.diff x i j) else 0 := by
  by_cases h : ∃ j, s(i,j) = e
  · obtain ⟨j,rfl⟩ := h
    rw [T.term_left,Finset.sum_eq_single j,ite_eq_left rfl]
    · intro k _ n
      exact ite_eq_right (fun b => n (by rcases Sym2.eq_iff.mp b with d | d <;> grind))
    simp
  push Not at h
  rw [T.term_other h]
  simp [h]

lemma pile_val (i : V) (S : Finset (Sym2 V)) (x : State A.n) :
    T.pile S i t x = ∑ j : V, if s(i,j) ∈ S then T.block i j t (CoulombR3.Section2.Particles.diff x i j) else 0 := by
  rw [pile,sum_eval]
  simp_rw [term_row]
  rw [Finset.sum_comm]
  simp

lemma pile_union (S R : Finset (Sym2 V)) (h : Disjoint S R) :
    T.pile (S ∪ R) = T.pile S + T.pile R := Finset.sum_union h
end Twin

namespace Twin
variable (T : Twin P Q) {t : Seg (P.commonTime Q)}
  {M : SimpleGraph V} {L : Layout V} {d : V → ℕ}

def whole := coeff (P.commonTime Q) T.hn T.left T.right

lemma whole_val (t : Seg (P.commonTime Q)) (x : State A.n) (i : Fin A.n) :
    T.whole t x i = ((x i).2, ∑ j, T.block i j t (CoulombR3.Section2.Particles.diff x i j)) := by
  rw [whole,T.full]; rfl

def allRows (V : Set (Fin A.n)) : Force (P.commonTime Q) V :=
  fun i => ⟨fun t => (vel i).comp (T.whole t),by fun_prop⟩

lemma allRows_val (i : V) (x : State A.n) :
    T.allRows V i t x = ∑ j, T.block i j t (CoulombR3.Section2.Particles.diff x i j) :=
  congrArg Prod.snd (T.whole_val t x i)

def frame (V : Set (Fin A.n)) := T.whole - boost (T.allRows V)

lemma free (V : Set (Fin A.n)) : Layout.Free V (T.frame V) := by
  intro s x i
  change (T.whole s x - boost (T.allRows V) s x) i = _
  rw [Pi.sub_apply,boost_on,allRows_val,whole_val,Prod.mk_sub_mk,sub_self,sub_zero]

lemma frame_dynamic (V : Set (Fin A.n)) : Dynamic (T.frame V) := by
  intro s x i
  change ((T.whole s x - boost (T.allRows V) s x) i).1 = (x i).2
  rw [Pi.sub_apply,Prod.fst_sub,T.whole_val]
  by_cases h : i ∈ V
  · rw [show boost (T.allRows V) s x i = _ from boost_on _ _ _ ⟨i,h⟩]
    exact sub_zero _
  rw [boost_off _ _ _ h]; exact sub_zero _

lemma frame_out {i : Fin A.n} (hi : i ∉ V) (x : State A.n) :
    T.frame V t x i = T.whole t x i := by
  change (T.whole t x - boost (T.allRows V) t x) i = _
  rw [Pi.sub_apply,boost_off _ _ _ hi,sub_zero]

def outside (V : Set (Fin A.n)) := Finset.univ.filter fun i => i ∉ V

def wall (V : Set (Fin A.n)) : Force (P.commonTime Q) V :=
  fun i => ⟨fun t => ∑ j ∈ outside V, (T.block i j t).comp (pos i),by fun_prop⟩

def feedback (V : Set (Fin A.n)) : Force (P.commonTime Q) V :=
  fun i => ⟨fun t => ∑ j ∈ outside V, (T.block i j t).comp (-pos j),by fun_prop⟩

lemma wall_val (i : V) (x : State A.n) :
    T.wall V i t x = ∑ j ∈ outside V, T.block i j t (pos i x) := by
  simp only [wall,ContinuousMap.coe_mk,sum_apply,ContinuousLinearMap.comp_apply]

lemma feedback_val (i : V) (x : State A.n) :
    T.feedback V i t x = ∑ j ∈ outside V, -(T.block i j t (pos j x)) := by
  simp only [feedback,ContinuousMap.coe_mk,sum_apply,ContinuousLinearMap.comp_apply,neg_apply,map_neg]

lemma feedback_acc (V : Set (Fin A.n)) : Accelerations (T.feedback V) := by
  intro i t v
  rw [feedback_val]
  apply Finset.sum_eq_zero
  intro j _
  rw [show pos j (fire i v) = 0 from congrArg Prod.fst (fire_apply i v j),map_zero,neg_zero]
end Twin

namespace Twin
variable (T : Twin P Q) {t : Seg (P.commonTime Q)}
  {M : SimpleGraph V} {L : Layout V} {d : V → ℕ}

def base (S : Finset (Sym2 V)) := T.frame V + boost (T.wall V + T.pile S)
def ref (M : SimpleGraph V) := T.base (edges M)

lemma base_val (S : Finset (Sym2 V)) (x : State A.n) (i : V) :
    T.base S t x i = ((x i).2,T.wall V i t x + T.pile S i t x) := by
  change (T.frame V t x + boost (T.wall V + T.pile S) t x) i = _
  rw [Pi.add_apply,boost_on,T.free V t x i,Prod.mk_add_mk,add_zero,zero_add]; rfl

lemma base_out (S : Finset (Sym2 V)) {j : Fin A.n} (h : j ∉ V) (x : State A.n) :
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

lemma ref_det (o : L.Rooted M d) (fit : L.Fits (P.commonTime Q)) :
    |(L.matrix T.ha (T.ref M)).det| = 1 :=
  o.det fit T.ha (T.free V) (T.internal M) rfl

lemma ref_reg (o : L.Rooted M d) (fit : L.Fits (P.commonTime Q)) :
    (L.matrix T.ha (T.ref M)).det ≠ 0 :=
  abs_pos.mp ((T.ref_det o fit).symm ▸ zero_lt_one)

lemma full_rows (V : Set (Fin A.n)) :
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
  · subst j; simp [CoulombR3.Section2.Particles.diff]
  simp [h]

lemma full_eq (V : Set (Fin A.n)) : T.whole = T.base (edges (⊤ : SimpleGraph V)) + boost (T.feedback V) := by
  rw [base,frame,T.full_rows,add_boost]
  abel
end Twin

end
end NewtonI.Coordinates
