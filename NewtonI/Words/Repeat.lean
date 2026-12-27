import NewtonI.Words.Visits

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace

namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {E V : Type*} {G : SimpleGraph V}

namespace Route
variable [DecidableEq V] {l R M : ℕ} (W : ForceWalk G l)
variable (Reg B : Set (Sym2 V))

def occurs {l : ℕ} (f : Fin l → Sym2 V) (e : Sym2 V) :=
  (Finset.univ.filter fun j => f j = e).card
def many (e : Sym2 V) := e ∈ Reg ∧ 2 ≤ occurs W.edges e
def extra {l : ℕ} (f : Fin l → Sym2 V) (Reg : Set (Sym2 V)) (e : Sym2 V) :=
  if e ∈ Reg then occurs f e - 1 else 0
def repeats := ∑ e ∈ distinct W, extra W.edges Reg e

lemma occurs_pos {e : Sym2 V} (h : e ∈ distinct W) : 0 < occurs W.edges e := by
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
  exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,he⟩⟩

lemma distinct_many :
    ((distinct W).filter (many W Reg)).card ≤ repeats W Reg := by
  rw [repeats,← Finset.sum_filter_of_ne (p:=fun e => many W Reg e)]
  · apply le_trans (show _ ≤ ∑ _ ∈ ((distinct W).filter (many W Reg)), (1:ℕ) by simp)
    apply Finset.sum_le_sum
    intro e he
    have h := (Finset.mem_filter.mp he).2
    rw [extra,ite_eq_left h.1]
    have := h.2
    omega
  intro e _ he
  by_cases hr : e ∈ Reg
  · rw [extra,ite_eq_left hr] at he
    exact ⟨hr,by omega⟩
  simp [extra,hr] at he

lemma raw_size :
    (raw W Reg Finset.univ).card =
      ((distinct W).filter fun e => e ∈ Reg).card + repeats W Reg := by
  let S := (distinct W).filter fun e => e ∈ Reg
  have h : ∀ i, W.edges i ∈ S ↔ W.edges i ∈ Reg := by
    intro i
    exact ⟨fun hi => (Finset.mem_filter.mp hi).2,fun hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),hi⟩⟩
  have hh := Finset.sum_card_fiberwise_eq_card_filter Finset.univ S W.edges
  simp only [h] at hh
  have hx : repeats W Reg = ∑ e ∈ S, (occurs W.edges e - 1) := by
    rw [repeats]
    simp only [S,Finset.sum_filter,extra]
  change (Finset.univ.filter fun j => W.edges j ∈ Reg).card = S.card + repeats W Reg
  rw [← hh,hx,show S.card = ∑ _ ∈ S, (1:ℕ) by simp,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  change occurs W.edges e = _
  have := occurs_pos W (Finset.mem_filter.mp he).1
  omega

variable [Fintype V]
lemma distinct_eq : distinct W = (Set.toFinite W.support.edgeSet).toFinset := by
  ext e
  simp [distinct,W.support_edgeSet,Set.mem_range]

lemma covered : (Set.toFinite W.support.verts).toFinset ⊆ seen W Finset.univ := by
  intro x hx
  obtain ⟨j,hj⟩ := (Set.Finite.mem_toFinset _).mp hx
  exact (seen_iff W).mpr (Or.inr ⟨j,Finset.mem_univ _,hj⟩)

lemma visit_bound (hd : Disjoint B Reg) (h : entering W Reg B)
    (hr : (distinct W).card + 1 ≤ (Set.toFinite W.support.verts).toFinset.card + R)
    (hb : ((distinct W).filter fun e => e ∈ B).card ≤ R)
    (hm : repeats W Reg ≤ M) : (visits W B).card ≤ 2*R+M := by
  have ha := balance_all W Reg
  unfold balance at ha
  rw [raw_size] at ha
  have he : ((distinct W).filter fun e => e ∈ Reg).card + (saved W Reg Finset.univ).card =
      (distinct W).card := Finset.card_filter_add_card_filter_not _
  have hc := Finset.card_le_card (covered W)
  have hv := count_visits W Reg B hd h
  omega
end Route

end
end NewtonI.Words
