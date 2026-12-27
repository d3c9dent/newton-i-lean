import NewtonI.Outside.Heads

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {i j v : V} {e f : Sym2 V} {n m l d : ℕ}
variable {s t L Y : ℝ} {k : Kernel V} {X Z : Signal V}

open Words
variable {B Reg : Set (Sym2 V)} {W : FullWalk V n} {E : Edges V l}
variable {r : Rules V} {R M : ℕ} {H : (⊤ : SimpleGraph V).Subgraph}

namespace Scheme
variable (A : Scheme V) {ret : Bool} {z : ℝ≥0∞}

local notation "rk" => CoulombR3.Section3.exteriorRank

def nreal (H : Support V) := (realPart H A.B).edgeSet.ncard
def takes (ret : Bool) (R : ℕ) := Finset.univ.filter fun H : Support V =>
  H.Connected ∧ 0 < A.nreal H ∧ A.nreal H ≤ A.r.n ∧ A.index ret H ≤ R ∧
    Disjoint A.r.H.edgeSet H.edgeSet ∧
    (ret = true → (A.r.H.verts ∩ H.verts).Nonempty) ∧
    A.CommonRoom ret H R

def limited (ret : Bool) (H : Support V) :=
  A.r.n ≤ A.nreal H ∨ A.cutoff ret (A.haltRank ret H)
def minimum (ret : Bool) (H : Support V) :=
  if ret = true ∧ jump A.r true H = 0 then 1 else 0

lemma take {E : Edges V (l+1)} {W : FullWalk V (n+1)} (p : A.Path ret E W z)
    (f : A.fits ret E W R) : W.support ∈ A.takes ret R := by
  have hc : 0 < (Set.range E).ncard := (Set.ncard_pos (s:=Set.range E)).mpr ⟨E 0,mem_range_self _⟩
  have he : A.nreal W.support = (Set.range E).ncard := by rw [nreal,p.trace.covers]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,W.support_connected (Nat.succ_pos n),
    he.symm ▸ hc,he.trans_le f.1,f.2.2.1,p.clear,?_,f.2.2.2⟩
  intro hr
  obtain ⟨h₁,_⟩ := p.origin hr
  change First A.r W at h₁
  exact ⟨_,h₁.1,W.mem_support_verts_of_vert (by omega) _⟩

lemma actual (h : A.Valid) (ht : H ∈ A.takes ret R) :
    A.index ret H = base A.r (A.relative ret) + jump A.r (A.relative ret) H := by
  obtain ⟨hc,_,_,_,hd,hf,_⟩ := (Finset.mem_filter.mp ht).2
  rw [index,root,base,jump]
  split
  next hr =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp hr
    exact exterior_rank_union _ _ _ (h.conn (by simpa using v)) hc hd (hf u)
  simp

lemma take_rank (h : A.Valid) (ht : H ∈ A.takes ret R) : rk A.r.F H ≤ R := by
  obtain ⟨_,_,_,hi,_,hf,_⟩ := (Finset.mem_filter.mp ht).2
  rw [A.actual h ht] at hi
  by_cases hr : A.relative ret = true
  · have p := (Set.ncard_pos (s:=A.r.H.verts ∩ H.verts)).mpr
      (hf (Bool.and_eq_true_iff.mp hr).1)
    simp [hr,jump,base] at hi
    omega
  simpa [hr,base,jump] using hi

lemma take_count (h : A.Valid) (ht : H ∈ A.takes ret R) :
    H.edgeSet.ncard ≤ A.nreal H + R := by
  obtain ⟨hc, _, _, _, hd, _, _⟩ := (Finset.mem_filter.mp ht).2
  exact (total_size hc fun e he hb hd' =>
      h.marked e hb hd' (Set.disjoint_right.mp hd he)).trans
    (Nat.add_le_add_left (A.take_rank h ht) _)

end Scheme

end
end NewtonI.Outside
