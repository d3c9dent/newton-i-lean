import CoulombR3.Section1.ProbeProof

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
noncomputable section
set_option maxHeartbeats 950000


/-- A measurable subevent of the requested probability. Useful when P
itself quantifies over uncountably many histories. -/
def High {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (d : ℝ) (P : Ω → Prop) :=
  ∃ E, MeasurableSet E ∧ μ.real E ≥ 1-d ∧ ∀ ω ∈ E, P ω

namespace High
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d e : ℝ} {P Q : Ω → Prop}

lemma mono (h : High μ d P) (f : ∀ ω, P ω → Q ω) : High μ d Q := by
  obtain ⟨E,m,hE,p⟩ := h
  exact ⟨E,m,hE,fun w hw => f _ (p w hw)⟩

lemma relax (h : High μ d P) (he : d ≤ e) : High μ e P := by
  obtain ⟨E,m,hE,p⟩ := h
  exact ⟨E,m,le_trans (by linarith) hE,p⟩

variable [IsProbabilityMeasure μ]
lemma sure (he : 0 ≤ e) (h : ∀ ω, P ω) : High μ e P :=
  ⟨univ,MeasurableSet.univ,by rw [probReal_univ]; linarith,fun w _ => h w⟩

omit [IsProbabilityMeasure μ] in
lemma given (h : High μ d P) {E : Set Ω} (hm : MeasurableSet E) (ha : ∀ᵐ ω ∂μ, ω ∈ E)
    (f : ∀ ω ∈ E, P ω → Q ω) : High μ d Q := by
  obtain ⟨G,m,hG,p⟩ := h
  refine ⟨G ∩ E,m.inter hm,?_,fun w hw => f w hw.2 (p w hw.1)⟩
  have h : G ∩ E =ᵐ[μ] G := ha.mono (fun _ he => (and_iff_left he))
  rwa [measureReal_congr h]

lemma inter (h : High μ d P) (g : High μ e Q) : High μ (d+e) (fun ω => P ω ∧ Q ω) := by
  obtain ⟨E,m,hE,p⟩ := h
  obtain ⟨G,n,hG,q⟩ := g
  refine ⟨E ∩ G,m.inter n,?_,fun w hw => ⟨p _ hw.1,q _ hw.2⟩⟩
  have he := measureReal_union_le (μ:=μ) Eᶜ Gᶜ
  rw [← compl_inter,measureReal_compl (m.inter n),measureReal_compl m,
    measureReal_compl n,probReal_univ] at he
  linarith

lemma all [Fintype ι] {R : ι → Ω → Prop} {w : ι → ℝ}
    (h : ∀ i, High μ (w i) (R i)) : High μ (∑ i, w i) (fun ω => ∀ i, R i ω) := by
  choose E m hE f using h
  exact ⟨⋂ i,E i,MeasurableSet.iInter m,probe_measureReal_iInter_ge_one_sub E m w hE,
    fun ω hω i => f _ _ (mem_iInter.mp hω i)⟩

lemma each [Fintype ι] {R : ι → Ω → Prop} (h : ∀ i, High μ d (R i)) :
    High μ (Fintype.card ι*d) (fun ω => ∀ i, R i ω) := by
  simpa only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul] using
    all (R:=R) (w:=fun _ => d) h

lemma finite (T : Finset ι) {R : ι → Ω → Prop} (h : ∀ i ∈ T, High μ d (R i)) :
    High μ (T.card*d) (fun ω => ∀ i ∈ T, R i ω) := by
  have hh := each (ι:=↥T) (μ:=μ) (R:=fun i => R i.val) (fun i => h i i.property)
  rw [Fintype.card_coe] at hh
  exact hh.mono fun _ g i hi => g ⟨i,hi⟩
end High

end
end NewtonI
