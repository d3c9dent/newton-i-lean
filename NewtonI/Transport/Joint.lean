import NewtonI.Transport.Empirical
import ColdMeanField.Section2.TransportDuality

/-! Couplings on general Borel spaces and the quadratic cost on metric
spaces. W₂ is evaluated where a finite-cost coupling is exhibited. -/
open Set Function MeasureTheory
open scoped Classical
namespace NewtonI.Transport
noncomputable section
set_option maxHeartbeats 650000
variable {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace V] {μ : Measure X} {ν : Measure Y}

structure Joint (μ : Measure X) (ν : Measure Y) where
  P : Measure (X × Y)
  left : P.map Prod.fst = μ
  right : P.map Prod.snd = ν

namespace Joint
variable (g : Joint μ ν)
instance prob [IsProbabilityMeasure μ] : IsProbabilityMeasure g.P :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (g.left.symm ▸
    (inferInstance : IsProbabilityMeasure μ))
lemma fst : MeasurePreserving Prod.fst g.P μ := ⟨measurable_fst,g.left⟩
lemma snd : MeasurePreserving Prod.snd g.P ν := ⟨measurable_snd,g.right⟩
lemma ae_left {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ z ∂g.P, p z.1 :=
  g.fst.quasiMeasurePreserving.ae h
lemma ae_right {p : Y → Prop} (h : ∀ᵐ y ∂ν, p y) : ∀ᵐ z ∂g.P, p z.2 :=
  g.snd.quasiMeasurePreserving.ae h
lemma int_left {f : X → ℝ} (h : Measurable f) : (∫ z, f z.1 ∂g.P) = ∫ x, f x ∂μ := by
  conv_rhs => rw [← g.left,integral_map measurable_fst.aemeasurable h.aestronglyMeasurable]
lemma int_right {f : Y → ℝ} (h : Measurable f) : (∫ z, f z.2 ∂g.P) = ∫ y, f y ∂ν := by
  conv_rhs => rw [← g.right,integral_map measurable_snd.aemeasurable h.aestronglyMeasurable]
def push {f : X → U} {q : Y → V} (hf : Measurable f) (hq : Measurable q) :
    Joint (μ.map f) (ν.map q) where
  P := g.P.map (fun z => (f z.1,q z.2))
  left := by
    have hm : Measurable (fun z : X × Y => (f z.1,q z.2)) := by fun_prop
    conv_rhs => rw [← g.left,Measure.map_map hf measurable_fst]
    rw [Measure.map_map measurable_fst hm]
    rfl
  right := by
    have hm : Measurable (fun z : X × Y => (f z.1,q z.2)) := by fun_prop
    conv_rhs => rw [← g.right,Measure.map_map hq measurable_snd]
    rw [Measure.map_map measurable_snd hm]
    rfl

def castTo {μ' : Measure X} {ν' : Measure Y} (hl : μ = μ') (hr : ν = ν') :
    Joint μ' ν' := ⟨g.P,g.left.trans hl,g.right.trans hr⟩

end Joint

section Cost
variable [PseudoMetricSpace X] {ρ₁ ρ₂ : Measure X}
def cost (z : X × X) := dist z.1 z.2 ^ 2
def costs (ρ₁ ρ₂ : Measure X) :=
  {r : ℝ | ∃ g : Joint ρ₁ ρ₂, Integrable cost g.P ∧ (∫ z, cost z ∂g.P) = r}
def W₂ (ρ₁ ρ₂ : Measure X) := Real.sqrt (sInf (costs ρ₁ ρ₂))
omit [MeasurableSpace X] in
lemma cost_nn (z : X × X) : 0 ≤ cost z := sq_nonneg _
lemma costs_lower (ρ₁ ρ₂ : Measure X) : 0 ∈ lowerBounds (costs ρ₁ ρ₂) := by
  rintro r ⟨g,_,rfl⟩; exact integral_nonneg cost_nn
lemma upper (g : Joint ρ₁ ρ₂) (h : Integrable cost g.P) :
    W₂ ρ₁ ρ₂ ^ 2 ≤ ∫ z, cost z ∂g.P := by
  have he : (∫ z, cost z ∂g.P) ∈ costs ρ₁ ρ₂ := ⟨g,h,rfl⟩
  rw [W₂,Real.sq_sqrt (le_csInf ⟨_,he⟩ (costs_lower _ _))]
  exact csInf_le ⟨0,costs_lower _ _⟩ he
lemma lower {c : ℝ} (g : Joint ρ₁ ρ₂) (h : Integrable cost g.P)
    (hl : ∀ q : Joint ρ₁ ρ₂, Integrable cost q.P → c^2 ≤ ∫ z, cost z ∂q.P) :
    c ≤ W₂ ρ₁ ρ₂ := by
  unfold W₂
  apply Real.le_sqrt_of_sq_le
  have hn : (costs ρ₁ ρ₂).Nonempty := ⟨_,g,h,rfl⟩
  refine le_csInf hn ?_
  rintro r ⟨q,hq,rfl⟩
  exact hl q hq
end Cost

end
end NewtonI.Transport
