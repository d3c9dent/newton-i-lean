import CoulombR3.Section3.PlainBorel
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Pins
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a b : X → ℝ} {f : X → ℝ → ℝ}

lemma Known.finite {α : Type} [Countable α] (v : X → α)
    (m : ∀ a, Known fun x => v x = a) {p : X → Prop}
    (g : ∀ a, ∃ l : X → Prop, Known l ∧ ∀ x, v x = a → (l x ↔ p x)) :
    Known p := by
  choose l u w using g
  exact (Known.some fun a => (m a).both (u a)).congr fun x =>
    ⟨fun ⟨a,t,r⟩ => (w a x t).mp r, fun q => ⟨v x,rfl,(w _ x rfl).mpr q⟩⟩

lemma Known.bits (f : X → I → Prop) (h : ∀ i, Known fun x => f x i)
    {p : X → Prop} (c : ∀ x y, (∀ i, f x i ↔ f y i) → p x → p y) :
    Known p := by
  let v x := Finset.univ.filter (f x)
  have m (a : Finset I) : Known fun x => v x = a := by
    refine (Known.all fun i => (h i).iff (Known.const (i ∈ a))).congr ?_
    intro x
    simp [Finset.ext_iff,v]
  apply Known.finite v m
  intro a
  refine ⟨fun _ => ∃ y, v y = a ∧ p y,Known.const _,?_⟩
  rintro x rfl
  refine ⟨fun ⟨y,t,u⟩ => c _ _ ?_ u,fun u => ⟨x,rfl,u⟩⟩
  intro i
  simpa [v] using (Finset.ext_iff.mp t i)

lemma Known.finset (f : X → Finset I) (h : ∀ i, Known fun x => i ∈ f x)
    (a : Finset I) : Known fun x => f x = a :=
  (Known.all fun i => (h i).iff (Known.const (i ∈ a))).congr (fun _ => Finset.ext_iff.symm)

lemma measurable_bits (f : X → I → Prop) (h : ∀ i, Known fun x => f x i)
    {α : Type} [MeasurableSpace α] {g : X → α}
    (c : ∀ x y, (∀ i, f x i ↔ f y i) → g x = g y) :
    Measurable g := by
  intro s _
  exact Known.bits f h (p:=fun x => g x ∈ s) (fun x y k w => (c x y k) ▸ w)

end
end CoulombR3.Section3.FirstEquality
