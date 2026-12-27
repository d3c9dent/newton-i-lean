import NewtonI.Append.Eventual
import NewtonI.Outside.Series

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside.Scheme
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {A : Scheme V} {H D : Support V}
variable {ret cut : Bool} {n m l R i : ℕ} {s N c α ε σ : ℝ}
variable {f g : Support V → ℝ} {W : ℕ → ℝ} {k : Kernel V} {S : Finset (Support V)}
local notation "rk" => CoulombR3.Section3.exteriorRank

structure Layer (A : Scheme V) (ret : Bool) (R n : ℕ) (cut : Bool) (l : ℕ)
    (S : Finset (Support V)) : Prop where
  count : n ∈ Finset.Icc 1 A.r.n
  extra : l ≤ 1
  take : ∀ H ∈ S, H ∈ A.takes ret R
  real : ∀ H ∈ S, A.nreal H = n
  test : ∀ H ∈ S, A.cutoff ret (A.haltRank ret H) ↔ cut = true
  min : ∀ H ∈ S, A.minimum ret H = l

namespace Layer
variable (L : Layer A ret R n cut l S)
include L

lemma connected (h : H ∈ S) : H.Connected :=
  (Finset.mem_filter.mp (L.take H h)).2.1

lemma nonempty (h : H ∈ S) : H.edgeSet.Nonempty := by
  have hp := (Finset.mem_filter.mp (L.take H h)).2.2.1
  obtain ⟨e,he⟩ := (Set.ncard_pos (s:=(realPart H A.B).edgeSet)).mp hp
  exact ⟨e,(real_edge.mp he).1⟩

lemma short (u : A.Valid) (h : H ∈ S) : H.edgeSet.ncard ≤ n + R := by
  rw [← L.real H h]
  exact A.take_count u (L.take H h)

lemma crossing (hr : ret = true) (h : H ∈ S) :
    Disjoint A.r.H.edgeSet H.edgeSet ∧ (A.r.H.verts ∩ H.verts).Nonempty :=
  ⟨(Finset.mem_filter.mp (L.take H h)).2.2.2.2.2.1,
    (Finset.mem_filter.mp (L.take H h)).2.2.2.2.2.2.1 hr⟩

lemma plus (hr : ret = true) (h : H ∈ S) (hl : l = 0) :
    1 < rk A.r.F H + (A.r.H.verts ∩ H.verts).ncard := by
  have he := L.min H h
  rw [minimum,jump,ite_eq_left rfl] at he
  by_contra! hx
  rw [ite_eq_left (And.intro hr (Nat.sub_eq_zero_of_le hx))] at he
  omega

lemma indices (u : A.Valid) (h : H ∈ S) (hr : ret = true) (hd : A.deep = false) :
    A.index ret H = rk A.r.F A.r.H + Append.extra A.r.F A.r.H H := by
  rw [A.actual u (L.take H h)]
  simp [base,jump,relative,hr,hd,Append.extra]

omit [Fintype V] L in
lemma absolute_rank (hr : A.relative ret = false) :
    A.index ret H = rk A.r.F H := by
  simp [index,root,hr]

lemma small (h : H ∈ S) (hr : A.relative ret = false) (hs : cut = true)
    (q : A.Limits R) : rankThreshold A.r.K A.r.δ (rk A.r.F H) ≤ -30 := by
  have hg := (L.test H h).mpr hs
  rw [cutoff,ite_eq_right (by simp [hr]),haltRank,ite_eq_right (by simp [hr])] at hg
  have anti : StrictAnti (rankThreshold A.r.K A.r.δ) := strictAnti_nat_of_succ_lt
    fun j => sub_pos.mp (rank_step29 q.hk q.hd q.hu j).1
  apply le_trans (anti.antitone hg)
  rw [q.g]
  exact (first_spec _ _ _).1

end Layer

def exponent (ret cut : Bool) (l : ℕ) (α ε : ℝ) :=
  5*ε + if cut then -20 else if ret then (if l = 0 then -α else 0) else 1

def Summed (A : Scheme V) (R : ℕ) (N c α ε : ℝ) (f : Support V → ℝ) :=
  ∀ ⦃ret n cut l S⦄, Layer A ret R n cut l S →
    ∑ H ∈ S, f H ≤ Append.bound n N c (exponent ret cut l α ε)

end
end NewtonI.Outside.Scheme
