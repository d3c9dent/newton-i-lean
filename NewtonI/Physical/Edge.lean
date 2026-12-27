import NewtonI.Physical.Signal

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

/-! Increasing orientation for unordered pairs. No edge or profile is
counted twice when both endpoints of a pair are inspected. -/
abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

namespace Edge
variable {n : ℕ} {i j k : Fin n} {e f : Edge n}

abbrev l (e : Edge n) := e.val.1
abbrev r (e : Edge n) := e.val.2
lemma lt (e : Edge n) : e.l < e.r := e.property
lemma ne (e : Edge n) : e.l ≠ e.r := e.lt.ne

def make (h : i ≠ j) : Edge n :=
  if hij : i < j then ⟨(i,j),hij⟩ else ⟨(j,i),lt_of_le_of_ne (not_lt.mp hij) h.symm⟩
lemma orientation (h : i ≠ j) :
    ((make h).l = i ∧ (make h).r = j) ∨ ((make h).l = j ∧ (make h).r = i) := by
  unfold make
  split
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
lemma mk_eq (e : Edge n) : make e.ne = e := by
  unfold make
  rw [dite_eq_left e.lt]
lemma flip (h : i ≠ j) : make h.symm = make h := by
  unfold make
  by_cases hl : i < j
  · rw [dite_eq_left hl,dite_eq_right (not_lt.mpr hl.le)]
  · rw [dite_eq_right hl,dite_eq_left (lt_of_le_of_ne (not_lt.mp hl) h.symm)]

def touch (e : Edge n) (i : Fin n) := i = e.l ∨ i = e.r
lemma first (h : i ≠ j) : (make h).touch i :=
  (orientation h).elim (fun hi => .inl hi.1.symm) (fun hi => .inr hi.2.symm)
lemma second (h : i ≠ j) : (make h).touch j := (flip h) ▸ first h.symm
lemma endpoints (h : i ≠ j) : (make h).touch k ↔ k = i ∨ k = j := by
  unfold touch
  rcases orientation h with ha|ha
  · rw [ha.1,ha.2]
  · rw [ha.1,ha.2,or_comm]
lemma ext (hi : e.touch i) (hj : e.touch j) (h : i ≠ j) : e = make h := by
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> subst i <;> subst j
  · exact (h rfl).elim
  · exact (mk_eq e).symm
  · rw [flip e.ne,mk_eq]
  · exact (h rfl).elim

lemma different (h : i ≠ j) (h' : i ≠ k) (g : j ≠ k) : make h ≠ make h' := by
  intro he
  have hm := second h
  rw [he,endpoints] at hm
  exact hm.elim h.symm g

def Adj (e f : Edge n) := e ≠ f ∧ (f.touch e.l ∨ f.touch e.r)
lemma adj_iff : e.Adj f ↔ e ≠ f ∧ ∃ i, e.touch i ∧ f.touch i := by
  constructor
  · rintro ⟨he,h|h⟩
    · exact ⟨he,e.l,.inl rfl,h⟩
    · exact ⟨he,e.r,.inr rfl,h⟩
  · rintro ⟨he,i,hi,hf⟩
    exact ⟨he,hi.elim (fun hl => .inl (hl ▸ hf)) (fun hr => .inr (hr ▸ hf))⟩
lemma Adj.symm (h : e.Adj f) : f.Adj e := by
  obtain ⟨he,i,hi,hf⟩ := adj_iff.mp h
  exact adj_iff.mpr ⟨he.symm,i,hf,hi⟩
lemma adjacent (h : i ≠ j) (h' : i ≠ k) (g : j ≠ k) : (make h).Adj (make h') :=
  adj_iff.mpr ⟨different h h' g,i,first h,first h'⟩
def neighbors (e : Edge n) := Finset.univ.filter e.Adj
lemma mem : f ∈ e.neighbors ↔ e.Adj f := by simp [neighbors]

variable {x : State n} {b : ℝ}
def tiny (x : State n) (b : ℝ) (e : Edge n) := binary b x e.l e.r
lemma tiny_iff (h : i ≠ j) : tiny x b (make h) ↔ binary b x i j := by
  unfold tiny
  rcases orientation h with ha|ha
  · rw [ha.1,ha.2]
  · rw [ha.1,ha.2]; exact ⟨binary_symm,binary_symm⟩

lemma partner (hm : e.touch i) (hb : tiny x b e) :
    ∃ j, ∃ h : i ≠ j, e = make h ∧ binary b x i j := by
  rcases hm with h|h <;> subst i
  · exact ⟨e.r,e.ne,(mk_eq e).symm,hb⟩
  · exact ⟨e.l,e.ne.symm,by rw [flip e.ne,mk_eq],binary_symm hb⟩

lemma unique (hm : x ∈ matching n b) (hi : e.touch i) (hj : f.touch i)
    (he : tiny x b e) (hf : tiny x b f) : e = f := by
  obtain ⟨j,h,he',h₁⟩ := partner hi he
  obtain ⟨k,g,hf',h₂⟩ := partner hj hf
  have h' := hm i j k h g h₁ h₂
  subst k
  exact he'.trans hf'.symm
end Edge

end
end NewtonI.Physical
