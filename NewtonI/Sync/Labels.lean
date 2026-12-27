import NewtonI.Sync.Window
import NewtonI.Graphs

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Timing
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix
open scoped Classical Sym2
set_option maxRecDepth 3800
variable {A : Cover.Family} {q : Settings} {n : ℕ} {t u p d U C D K N L r b s : ℝ}

abbrev PairId (n : ℕ) := Sym2 (Fin n)
def key (e : Edge n) : PairId n := s(e.l,e.r)

lemma key_injective : Injective (key (n:=n)) := by
  intro e f h
  rcases Sym2.eq_iff.mp h with ho|ho
  · exact Subtype.ext (Prod.ext ho.1 ho.2)
  · exact False.elim (e.lt.not_ge (ho.2.le.trans (f.lt.le.trans ho.1.ge)))

lemma key_ne (e : Edge n) : ¬(key e).IsDiag :=
  fun h => e.ne (Sym2.mk_isDiag_iff.mp h)

lemma key_make {i j : Fin n} (h : i ≠ j) : key (Edge.make h) = s(i,j) :=
  Sym2.eq_iff.mpr (Edge.orientation h)

lemma edge_exists (hn : 3 ≤ n) (e : PairId n) : ∃ f : Edge n, ¬e.IsDiag → key f = e := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    by_cases h : i = j
    · exact ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by exact Nat.zero_lt_one⟩,
        fun hn => False.elim (hn (Sym2.mk_isDiag_iff.mpr h))⟩
    exact ⟨Edge.make h,fun _ => key_make h⟩

/-- Diagonal values are immaterial to every simple-graph statement.
Choose any edge on the diagonal so that all auxiliary quantities are defined. -/
def edge (hn : 3 ≤ n) (e : PairId n) := (edge_exists hn e).choose
lemma edge_spec (hn : 3 ≤ n) {e : PairId n} (he : ¬e.IsDiag) :
    key (edge hn e) = e := (edge_exists hn e).choose_spec he
@[simp] lemma edge_key (hn : 3 ≤ n) (e : Edge n) : edge hn (key e) = e :=
  key_injective (edge_spec hn (key_ne e))
lemma edge_pair (hn : 3 ≤ n) {i j : Fin n} (h : i ≠ j) :
    edge hn s(i,j) = Edge.make h := by rw [← key_make h,edge_key]

lemma sum_stamps {m : ℕ} (f : ℕ → ℝ) :
    (∑ i : Fin m, f (i.val+1)) = ∑ j ∈ Finset.Icc 1 m, f j := by
  refine Finset.sum_bij' (fun i _ => i.val+1)
    (fun j hj => ⟨j-1,by simp only [Finset.mem_Icc] at hj;omega⟩)
    (fun i _ => Finset.mem_Icc.mpr ⟨by omega,i.isLt⟩)
    (fun _ _ => Finset.mem_univ _) (fun i _ => Fin.ext (by simp)) ?_ (fun _ _ => rfl)
  intro j hj
  exact Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1

end
end NewtonI.Timing
