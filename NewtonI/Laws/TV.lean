import NewtonI.Laws.Product

/-! Newton-I, §9.3. We use the supremum over events, with range [0,1].
The failure state is a separate point, also for the one-time marginal. -/
open MeasureTheory Set
open scoped ENNReal
namespace NewtonI
noncomputable section

abbrev Killed (X : Type*) := X ⊕ Unit

variable {X : Type*} [MeasurableSpace X]

def tv (P Q : Measure X) : ℝ := ⨆ B : {B : Set X // MeasurableSet B}, |P.real B - Q.real B|

theorem tv_le {P Q : Measure X} {c : ℝ}
    (h : ∀ B, MeasurableSet B → |P.real B - Q.real B| ≤ c) : tv P Q ≤ c := by
  have : Nonempty {B : Set X // MeasurableSet B} := ⟨⟨∅,MeasurableSet.empty⟩⟩
  exact ciSup_le fun B => h _ B.property

theorem prob_real_le (P : Measure X) [IsProbabilityMeasure P] (A : Set X) :
    P.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ

theorem tv_bound (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Set X) :
    |P.real A - Q.real A| ≤ 1 := by
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans (prob_real_le P A),
    (sub_le_self _ measureReal_nonneg).trans (prob_real_le Q A)⟩

theorem tv_one (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tv P Q ≤ 1 := tv_le fun B _ => tv_bound P Q B

theorem tv_ge (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set X} (h : MeasurableSet A) : |P.real A - Q.real A| ≤ tv P Q := by
  refine le_ciSup_of_le ?_ ⟨A,h⟩ le_rfl
  exact ⟨1,forall_mem_range.mpr fun B => tv_bound P Q B⟩

theorem tv_of_singular (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set X} (h : MeasurableSet A) (hP : P A = 0) (hQ : Q A = 1) : tv P Q = 1 := by
  apply le_antisymm (tv_one P Q)
  simpa only [measureReal_def,hP,hQ,ENNReal.toReal_zero,ENNReal.toReal_one,
    zero_sub,abs_neg,abs_one] using tv_ge P Q h

theorem tv_triangle (P Q R : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    tv P R ≤ tv P Q + tv Q R :=
  tv_le fun A h => (abs_sub_le _ (Q.real A) _).trans (add_le_add (tv_ge P Q h) (tv_ge Q R h))

theorem prob_image {Y : Type*} [MeasurableSpace Y] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → Y} (h : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance

def live (μ : Measure X) : Measure (Killed X) := μ.map Sum.inl
instance live_prob (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (live μ) := prob_image measurable_inl

end
end NewtonI
