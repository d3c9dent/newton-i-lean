import CoulombR3.Section3.DiagonalChain
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter
open scoped Interval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b t : ℝ} {f g F G : ℝ → E}


def cross (H : Support V) (i : V) : Family V :=
  (Finset.univ.filter fun j => j ∉ H.verts).image fun j => s(i,j)

def jointSet (H : Support V) (i j : V) := insert s(i,j) (cross H i ∪ cross H j)

variable {H : Support V} {r : Rules V} {i j : V} {e : Sym2 V}
  {P : (⊤ : SimpleGraph V).Walk i j}

lemma mem_cross : e ∈ cross H i ↔ ∃ j ∉ H.verts, s(i,j) = e := by simp [cross]

lemma cross_out (h : e ∈ cross H i) : e ∉ edges H := by
  obtain ⟨v,hv,rfl⟩ := mem_cross.mp h
  intro m
  have a : H.Adj i v := (Set.Finite.mem_toFinset _).mp m
  exact hv (H.edge_vert a.symm)

lemma no_repeat (hi : i ∈ H.verts) (_hj : j ∈ H.verts) (hne : i ≠ j) :
    Disjoint (cross H i) (cross H j) := by
  apply Finset.disjoint_left.mpr
  intro u x y
  obtain ⟨a,_,rfl⟩ := mem_cross.mp x
  obtain ⟨b,hb,eq⟩ := mem_cross.mp y
  rcases Sym2.eq_iff.mp eq with h|h
  · exact hne h.1.symm
  exact hb (h.2.symm ▸ hi)

lemma crossing {v w : V} (h : s(v,w) ∈ edgeList (cross r.H) P.support) :
    (v ∈ P.support ∧ w ∉ r.H.verts) ∨ (w ∈ P.support ∧ v ∉ r.H.verts) := by
  obtain ⟨z,hz,h⟩ := mem_list.mp h
  obtain ⟨u,hu,eq⟩ := mem_cross.mp h
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨hz,hu⟩
  exact .inr ⟨hz,hu⟩

lemma path_along (simple : P.IsPath) (inside : P.toSubgraph ≤ r.H) :
    Along r (edgeList (cross r.H) P.support) P := by
  refine ⟨simple,inside,fun _ _ m => crossing (Finset.mem_sdiff.mp m).1,?_⟩
  have h : Disjoint (edgeList (cross r.H) P.support) (edges r.H) := by
    apply Finset.disjoint_left.mpr
    intro e he
    obtain ⟨u,_,m⟩ := mem_list.mp he
    exact cross_out m
  rw [Finset.disjoint_iff_inter_eq_empty.mp h]
  simp

lemma joint_inner (h : e ∈ jointSet H i j) (m : e ∈ edges H) : e = s(i,j) := by
  rcases Finset.mem_insert.mp h with t|t
  · exact t
  rcases Finset.mem_union.mp t with x|x <;> exact (cross_out x m).elim

lemma joint_along (h : r.H.Adj i j) :
    Along r (jointSet r.H i j) (.cons (r.H.adj_sub h) .nil) := by
  have m : s(i,j) ∈ edges r.H := (Set.Finite.mem_toFinset _).mpr h
  refine ⟨Walk.IsPath.mk' (by simp [h.ne]),?_,?_,?_⟩
  · simp [Walk.toSubgraph,h,h.snd_mem]
  · intro u v h'
    have t := Finset.mem_sdiff.mp h'
    have a := Finset.mem_of_mem_insert_of_ne t.1 (by rintro eq; exact t.2 (eq.symm ▸ m))
    apply crossing
    simpa [edgeList] using a
  apply le_trans _ (Finset.card_singleton s(i,j)).le
  apply Finset.card_le_card
  intro e a
  exact Finset.mem_singleton.mpr (joint_inner (Finset.mem_inter.mp a).1 (Finset.mem_inter.mp a).2)

variable {s T N ε ν : ℝ} {k : Kernel V} {joint : Sym2 V → Prop}

def Raw (k : Kernel V) (s : ℝ) (J : Family V) (A : Field V E) :=
    ∀ e ∈ J, StronglyMeasurable (A e) ∧ ∀ t ∈ Icc 0 s, ‖A e t‖ₑ ≤ k e t

omit [Fintype V] [CompleteSpace E] in
lemma Raw.coeff {J : Family V} {A : Field V E} (p : Raw k s J A) : Coeff k s J A := by
  intro e he
  refine ⟨(p e he).1,?_⟩
  intro u hu
  rw [two_mul]
  exact (p e he).2 u hu |>.trans le_self_add

theorem path_norm [FiniteDimensional ℝ E] (p : Uniform r s T N ε ν k joint)
    (bk : Limited k s) (hn : 0 ≤ N) (simple : P.IsPath) (inside : P.toSubgraph ≤ r.H)
    (I : V → Trip s) (ht : totalTime I P.support ≤ T)
    (A : V → Field V E) (cfg : ∀ i ∈ P.support, Raw k s (cross r.H i) (A i)) :
    (∃ R : V → Op (E × E), ∀ i ∈ P.support, Transfer (I i) (cross r.H i) (A i) (R i)) ∧
    ∀ R : V → Op (E × E), (∀ i ∈ P.support, Transfer (I i) (cross r.H i) (A i) (R i)) →
      (ordered R P.support).det = 1 ∧ ‖ordered R P.support‖ ≤ N^(6*ε) := by
  have q := path_along simple inside
  have raw := fun i hi => (cfg i hi).coeff
  refine ⟨exists_ordered bk raw I,fun R tr => ⟨ordered_det tr,?_⟩⟩
  have a := p.norm q (.inl rfl) (fun e he h => by
    obtain ⟨v,_,m⟩ := mem_list.mp he
    exact (cross_out m h).elim) hn (U:=ordered R P.support) ht
    (chain_run simple.support_nodup (fun i hi j hj => no_repeat (q.old i hi) (q.old j hj)) raw tr)
  simpa using a

end
end CoulombR3.Section3.Diagonal
