import CoulombR3.Section3.SpreadCut
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

variable {S : Finset (Sym2 V)} {u v z : V} {e f : Sym2 V} {c t : Sym2 V → ℝ}
    {tree : D.IsTree}
open Reduction.Blocks

def ringOf (tree : D.IsTree) (e : Sym2 V) : Finset (Sym2 V) :=
  insert e (treePath D tree (ends e).1 (ends e).2).edges.toFinset

lemma self_mem (tree : D.IsTree) (e : Sym2 V) : e ∈ ringOf tree e := Finset.mem_insert_self ..

lemma ring_mk (tree : D.IsTree) (u v : V) :
    ringOf tree s(u,v) = insert s(u,v) (treePath D tree u v).edges.toFinset := by
  unfold ringOf
  rcases Sym2.eq_iff.mp (ends_eq s(u,v)) with h|h
  · rw [h.1,h.2]
  rw [h.1,h.2,←treePath_reverse D tree u v,Walk.edges_reverse,List.toFinset_reverse]

def leftTime (tree : D.IsTree) (t : Sym2 V → ℝ) (e : Sym2 V) :=
  (ringOf tree e).inf' ⟨e,self_mem tree e⟩ t

def rightTime (tree : D.IsTree) (t : Sym2 V → ℝ) (e : Sym2 V) :=
  (ringOf tree e).sup' ⟨e,self_mem tree e⟩ t

def width (tree : D.IsTree) (t : Sym2 V → ℝ) (e : Sym2 V) :=
  rightTime tree t e - leftTime tree t e

lemma bracket (t : Sym2 V → ℝ) (m : f ∈ ringOf tree e) :
    t f ∈ Icc (leftTime tree t e) (rightTime tree t e) :=
  ⟨Finset.inf'_le t m,Finset.le_sup' t m⟩

lemma exceeds {z' : Sym2 V} (a : f ∈ ringOf tree e) (b : z' ∈ ringOf tree e) :
    |t f-t z'| ≤ width tree t e := by
  obtain ⟨h,i⟩ := bracket t a
  obtain ⟨j,k⟩ := bracket t b
  rw [abs_le,width]
  constructor <;> linarith

def closing (D : SimpleGraph V) (S : Finset (Sym2 V)) := S.filter fun e => e ∉ D.edgeSet

lemma spans_cover (tree : D.IsTree) (cy : loopSet G S) (m : e ∈ S) (w : f ∈ S) :
    Ico (t e) (t f) ⊆ ⋃ d ∈ closing D S, Icc (leftTime tree t d) (rightTime tree t d) := by
  rintro s ⟨a,b⟩
  by_contra bad
  let c (j : Sym2 V) : ℝ := if t j ≤ s then 1 else 0
  have x : Exact S c := by
    apply exact_of_paths tree
    intro u v i n l h
    have p : s(u,v) ∈ closing D S := Finset.mem_filter.mpr ⟨i,n⟩
    have q := bracket t (show l ∈ ringOf tree s(u,v) by rw [ring_mk]; simp [h])
    have r := bracket t (self_mem tree s(u,v))
    unfold c
    apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
    apply propext
    exact ⟨fun j => le_of_not_gt fun k => bad (mem_iUnion₂.mpr ⟨_,p,q.1.trans j,k.le.trans r.2⟩),
      fun j => le_of_not_gt fun k => bad (mem_iUnion₂.mpr ⟨_,p,r.1.trans j,k.le.trans q.2⟩)⟩
  have h := constant cy x m w
  simp [c,a,b.not_ge] at h

end
end CoulombR3.Section3.Spread
