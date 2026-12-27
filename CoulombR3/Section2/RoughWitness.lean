import CoulombR3.Section2.RoughPaidProduct

open Set SimpleGraph MeasureTheory
open scoped ENNReal Interval
namespace CoulombR3.Section2
open CoulombR3.Section1
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Countable unions of closed time tests. The index is chosen before
projecting the common witness time, including for strict inequalities. -/
def RoughWitness (P : Ω → ℝ → Prop) : Prop :=
  ∃ f : ℕ → Ω → ℝ → ℝ,
    (∀ n t, Measurable fun p => f n p t) ∧
    (∀ n p, Continuous (f n p)) ∧
    ∀ p t, P p t ↔ ∃ n, f n p t ≤ 0

namespace RoughWitness
variable {P Q : Ω → ℝ → Prop}
theorem conj (h : RoughWitness P) (k : RoughWitness Q) :
    RoughWitness fun p t => P p t ∧ Q p t := by
  obtain ⟨f,hf,cf,ef⟩ := h
  obtain ⟨g,hg,cg,eg⟩ := k
  refine ⟨fun n p t => max (f n.unpair.1 p t) (g n.unpair.2 p t),
    fun n t => (hf _ t).max (hg _ t), fun n p => (cf _ p).max (cg _ p),?_⟩
  intro p t
  simp only [ef,eg]
  constructor
  · rintro ⟨⟨i,hi⟩,j,hj⟩
    exact ⟨Nat.pair i j,by simpa using max_le hi hj⟩
  · rintro ⟨n,hn⟩
    exact ⟨⟨_,(max_le_iff.mp hn).1⟩,_,(max_le_iff.mp hn).2⟩

theorem disj (h : RoughWitness P) (k : RoughWitness Q) :
    RoughWitness fun p t => P p t ∨ Q p t := by
  obtain ⟨f,hf,cf,ef⟩ := h
  obtain ⟨g,hg,cg,eg⟩ := k
  refine ⟨fun n p t => min (f n.unpair.1 p t) (g n.unpair.2 p t),
    fun n t => (hf _ t).min (hg _ t), fun n p => (cf _ p).min (cg _ p),?_⟩
  intro p t
  simp only [ef,eg]
  constructor
  · rintro (⟨i,hi⟩|⟨j,hj⟩)
    · exact ⟨Nat.pair i 0,by simp [hi]⟩
    · exact ⟨Nat.pair 0 j,by simp [hj]⟩
  · rintro ⟨n,hn⟩
    exact (min_le_iff.mp hn).imp (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)

theorem static (p : Prop) : RoughWitness (Ω := Ω) fun _ _ => p := by
  classical
  exact ⟨fun _ _ _ => if p then 0 else 1,fun _ _ => measurable_const,
    fun _ _ => continuous_const,fun _ _ => by by_cases h : p <;> simp [h]⟩

theorem exFin {n : ℕ} (R : Fin n → Ω → ℝ → Prop) (h : ∀ i, RoughWitness (R i)) :
    RoughWitness fun p t => ∃ i, R i p t := by
  suffices hh : ∀ s : Finset (Fin n), RoughWitness fun p t => ∃ i ∈ s, R i p t by
    simpa using hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (static (Ω := Ω) False)
  | @insert i s _ ih => simpa only [Finset.exists_mem_insert] using (h i).disj ih

theorem le {f g : Ω → ℝ → ℝ}
    (hf : ∀ t, Measurable fun p => f p t) (cf : ∀ p, Continuous (f p))
    (hg : ∀ t, Measurable fun p => g p t) (cg : ∀ p, Continuous (g p)) :
    RoughWitness fun p t => f p t ≤ g p t :=
  ⟨fun _ p t => f p t - g p t,fun _ t => (hf t).sub (hg t),
    fun _ p => (cf p).sub (cg p),fun _ _ => by simp⟩

theorem lt {f g : Ω → ℝ → ℝ}
    (hf : ∀ t, Measurable fun p => f p t) (cf : ∀ p, Continuous (f p))
    (hg : ∀ t, Measurable fun p => g p t) (cg : ∀ p, Continuous (g p)) :
    RoughWitness fun p t => f p t < g p t := by
  refine ⟨fun n p t => f p t - g p t + 1 / ((n:ℝ)+1),
    fun _ t => ((hf t).sub (hg t)).add measurable_const,
    fun _ p => ((cf p).sub (cg p)).add continuous_const,?_⟩
  intro p t
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    exact ⟨n,by linarith⟩
  · rintro ⟨n,hn⟩
    linarith [show (0:ℝ) < 1/((n:ℝ)+1) by positivity]

theorem hit {E : Set Ω} {T η : ℝ} {gap : Ω → ℝ → ℝ} (h : RoughWitness P)
    (he : MeasurableSet E) (ht : 0 ≤ T)
    (hm : ∀ t ∈ Icc 0 T, Measurable fun p => gap p t)
    (hc : ∀ p, ContinuousOn (gap p) (Icc 0 T)) :
    MeasurableSet {p | p ∈ E ∧ ∃ t ∈ Icc 0 T, gap p t ≤ η ∧ P p t} := by
  obtain ⟨f,hf,cf,ef⟩ := h
  have eq : {p | p ∈ E ∧ ∃ t ∈ Icc 0 T, gap p t ≤ η ∧ P p t} =
      ⋃ n, roughJointHit E T 0 η (fun _ => 0) gap (f n) := by
    ext p
    simp only [mem_iUnion,roughJointHit,mem_setOf_eq,ef,abs_nonneg,true_and]
    grind
  rw [eq]
  exact MeasurableSet.iUnion fun n => roughJointHit_measurable he ht measurable_const hm
    (fun t _ => hf n t) hc (fun p => (cf n p).continuousOn)
end RoughWitness
end CoulombR3.Section2
