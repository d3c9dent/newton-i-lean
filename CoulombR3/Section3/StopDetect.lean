import CoulombR3.Section3.StopGauges
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {T : ℝ} {f g : X → ℝ → ℝ} {a b : X → ℝ}
    {p q : X → ℝ → Prop}

/-- A closed inequality on the prefix, with a Borel evaluation at each Borel time. -/
def Detect (T : ℝ) (p : X → ℝ → Prop) :=
  ∃ f, Gauge T f ∧ ∀ x t, t ∈ Icc 0 T → (p x t ↔ 0 ≤ f x t)

lemma Gauge.le (h : Gauge T f) (u : Gauge T g) : Detect T fun x t => f x t ≤ g x t :=
  ⟨_,u.sub h,fun _ _ _ => sub_nonneg.symm⟩

namespace Detect
lemma congr (h : Detect T p) (v : ∀ x t, t ∈ Icc 0 T → (p x t ↔ q x t)) : Detect T q := by
  obtain ⟨f,m,b⟩ := h
  exact ⟨f,m,fun x t ht => (v _ _ ht).symm.trans (b x t ht)⟩

lemma known {a : X → Prop} (h : Known a) : Detect T fun x _ => a x :=
  ⟨_,Gauge.fixed (a:=fun x => if a x then 0 else -1)
    (Measurable.ite h measurable_const measurable_const),fun x _ _ => by by_cases v : a x <;> simp [v]⟩
lemma const (c : Prop) : Detect T fun _ : X => fun _ => c := known (Known.const c)

lemma both (h : Detect T p) (u : Detect T q) : Detect T fun x t => p x t ∧ q x t := by
  obtain ⟨f,m,b⟩ := h
  obtain ⟨g,v,d⟩ := u
  exact ⟨_,m.min v,fun x t ht => by dsimp only; rw [le_min_iff,b _ _ ht,d _ _ ht]⟩
lemma either (h : Detect T p) (u : Detect T q) : Detect T fun x t => p x t ∨ q x t := by
  obtain ⟨f,m,b⟩ := h
  obtain ⟨g,v,d⟩ := u
  exact ⟨_,m.max v,fun x t ht => by dsimp only; rw [le_max_iff,b _ _ ht,d _ _ ht]⟩

variable {α : Type} {r : α → X → ℝ → Prop}

lemma any {D : Finset α} (u : ∀ i ∈ D, Detect T (r i)) :
    Detect T fun x t => ∃ i ∈ D, r i x t := by
  induction D using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty,false_and,exists_false]; exact const _
  | @insert a D k ih =>
    simp only [Finset.exists_mem_insert]
    exact (u a (Finset.mem_insert_self ..)).either (ih fun i m => u i (Finset.mem_insert_of_mem m))

lemma each {D : Finset α} (u : ∀ i ∈ D, Detect T (r i)) :
    Detect T fun x t => ∀ i ∈ D, r i x t := by
  induction D using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty,false_implies,implies_true]; exact const _
  | @insert a D k ih =>
    simp only [Finset.forall_mem_insert]
    exact (u a (Finset.mem_insert_self ..)).both (ih fun i m => u i (Finset.mem_insert_of_mem m))

lemma some [Finite α] (u : ∀ i, Detect T (r i)) :
    Detect T fun x t => ∃ i, r i x t := by
  let _ := Fintype.ofFinite α
  exact (any (D:=Finset.univ) (fun i _ => u i)).congr fun _ _ _ => by simp

lemma take [Finite α] {c : α → Prop} (u : ∀ i, c i → Detect T (r i)) :
    Detect T fun x t => ∃ i, c i ∧ r i x t := by
  apply some
  intro i
  by_cases h : c i
  · exact (const _).both (u i h)
  simp only [h,false_and]; exact const _

end Detect

end
end CoulombR3.Section3.Stop
