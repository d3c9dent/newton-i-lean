import NewtonI.Start.BoostLaw
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartLeaf.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


abbrev iid (F : NewtonBackground) (I : Type) [Fintype I] := Measure.pi (fun _ : I => law F)

def pairs {α : Type} (f : Pt → α) (even : ∀ z, f (-z) = f z)
    (u : I → Pt) : Sym2 I → α :=
  Sym2.lift ⟨fun x y => f (u x - u y),fun x y => by
    show f (u x - u y) = f (u y - u x)
    rw [←neg_sub (u y),even]⟩

lemma pairs_eq {α : Type} {f : Pt → α} (e : ∀ z, f (-z) = f z)
    (u : I → Pt) (x y : I) : pairs f e u s(x,y) = f (u x - u y) := rfl

lemma pairs_meas {α : Type} [MeasurableSpace α] {f : Pt → α} (hf : Measurable f)
    (e : ∀ z, f (-z) = f z) (w : Sym2 I) : Measurable fun u => pairs f e u w := by
  induction w using Sym2.ind with
  | _ x y => exact hf.comp ((measurable_pi_apply x).sub (measurable_pi_apply y))

structure Kernel (F : NewtonBackground) where
  f : Pt → ℝ≥0∞
  even : ∀ z, f (-z) = f z
  meas : Measurable f
  price : ℝ≥0∞
  one : ∀ x : Pt, (∫⁻ y, f (x-y) ∂law F) ≤ price

namespace Kernel
variable (g : Kernel F)

lemma leaf {i j : I} (ne : i ≠ j) {q : (I → Pt) → ℝ≥0∞} (m : Measurable q)
    (eq : ∀ x a, q (update x i a) = q x) :
    (∫⁻ x, g.f (x j - x i) * q x ∂iid F I) ≤ g.price * ∫⁻ x, q x ∂iid F I := by
  rw [←lintegral_const_mul _ m]
  have p : Measurable fun x : I → Pt => g.f (x j - x i) :=
    g.meas.comp ((measurable_pi_apply j).sub (measurable_pi_apply i))
  apply lintegral_le_of_lmarginal_le (μ:=fun _ : I => law F) {i}
    (p.mul m) (m.const_mul _)
  rw [lmarginal_singleton,lmarginal_singleton]
  intro x
  simp only [Pi.mul_apply,update_self,update_of_ne ne.symm,eq]
  have me : Measurable fun y => g.f (x j - y) := g.meas.comp (measurable_const.sub measurable_id)
  rw [lintegral_mul_const _ me,lintegral_const,measure_univ,mul_one]
  exact mul_le_mul_left (g.one _) _

def product (l : V ↪ I) (S : Finset (Sym2 V)) (x : I → Pt) :=
  ∏ e ∈ S, pairs g.f g.even (x ∘ l) e

lemma product_meas (l : V ↪ I) (S : Finset (Sym2 V)) : Measurable (g.product l S) := by
  refine Finset.measurable_prod (f:=fun e x => pairs g.f g.even (x ∘ l) e) S ?_
  intro e _
  exact (pairs_meas g.meas g.even e).comp
    (show Measurable (fun x : I → Pt => x ∘ l) by fun_prop)

lemma product_update (l : V ↪ I) (S : Finset (Sym2 V)) (i : V)
    (none : ∀ e ∈ S, i ∉ e) (x : I → Pt) (a : Pt) :
    g.product l S (update x (l i) a) = g.product l S x := by
  apply Finset.prod_congr rfl
  intro e he
  have h := none e he
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.mem_iff,not_or] at h
    simp [pairs_eq,update_of_ne (l.injective.ne (Ne.symm h.1)),update_of_ne (l.injective.ne (Ne.symm h.2))]

end Kernel

end
end NewtonI.Start
