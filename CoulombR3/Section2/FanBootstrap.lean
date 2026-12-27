import CoulombR3.Section2.FanMain

/-!
# Counting disjoint paths for the fan estimate

For a fixed deterministic endpoint pair, each candidate path is tested on its
internal sample labels. This module derives the ordered-tuple estimate from the
one-path expectations and independence of disjoint label sets.
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical

namespace CoulombR3.Section2

private theorem measure_disjoint_cylinders
    {Ω I A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [DecidableEq I]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {sample : I → Ω → Z} (hind : iIndepFun sample P) (hmeas : ∀ i, Measurable (sample i))
    (labels : A → Finset I) (test : ∀ a, Set (labels a → Z))
    (htest : ∀ a, MeasurableSet (test a))
    (s : Finset A)
    (hdisjoint : (s : Set A).Pairwise fun a b => Disjoint (labels a) (labels b)) :
    let event := fun a => (fun ω (i : labels a) => sample i.1 ω) ⁻¹' test a
    P.real (⋂ a ∈ s, event a) = ∏ a ∈ s, P.real (event a) := by
  classical
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let U := s.biUnion labels
    have hU : Disjoint (labels a) U := by
      rw [Finset.disjoint_left]
      intro i hi hiU
      obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp hiU
      exact Finset.disjoint_left.mp
        (hdisjoint (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hb)
          (fun h => ha (h ▸ hb))) hi hib
    let lift (b : s) (i : labels b.1) : U := ⟨i.1, Finset.mem_biUnion.mpr ⟨b.1, b.2, i.2⟩⟩
    let tail : Set (U → Z) := ⋂ b : s, (fun x (i : labels b.1) => x (lift b i)) ⁻¹' test b.1
    have htail : MeasurableSet tail := by
      apply MeasurableSet.iInter
      intro b
      exact (htest b.1).preimage (Measurable.of_eval fun i => measurable_pi_apply (lift b i))
    have heq :
        (fun ω (i : U) => sample i.1 ω) ⁻¹' tail =
          ⋂ b ∈ s, (fun ω (i : labels b) => sample i.1 ω) ⁻¹' test b := by
      ext ω
      simp only [tail, Set.mem_preimage, Set.mem_iInter, Subtype.forall]
      rfl
    have hfact := (hind.indepFun_finset (labels a) U hU hmeas).measure_inter_preimage_eq_mul
      (test a) tail (htest a) htail
    rw [heq] at hfact
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, Measure.real, hfact, ENNReal.toReal_mul]
    simp only [Measure.real] at ih ⊢
    rw [ih (hdisjoint.mono (by
      intro x hx
      exact Finset.mem_insert_of_mem hx))]

/-- Step 4 of `p:fan` for sample-cylinder tests. The sum of the one-path probabilities
for a fixed endpoint pair controls the expected number of disjoint ordered tuples. -/
theorem fan_disjoint_tuple_expectation
    {Ω I A : Type*} [MeasurableSpace Ω] [DecidableEq I] [Fintype A]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {sample : I → Ω → CoulombR3.Section1.PhasePoint}
    (hind : iIndepFun sample P) (hmeas : ∀ i, Measurable (sample i))
    (labels : A → Finset I)
    (test : ∀ a, Set (labels a → CoulombR3.Section1.PhasePoint))
    (htest : ∀ a, MeasurableSet (test a)) (m : ℕ) :
    let event := fun a => (fun ω (i : labels a) => sample i.1 ω) ⁻¹' test a
    let tupleEvent := fun t : Fin m → A =>
      if Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) then ⋂ i, event (t i) else ∅
    let count := fun ω => ∑ t : Fin m → A, (tupleEvent t).indicator (fun _ => (1 : ℝ)) ω
    (∀ ω, 0 ≤ count ω) ∧ Integrable count P ∧
      (∫ ω, count ω ∂P) ≤ (∑ a, P.real (event a)) ^ m ∧
      (∀ ω, 1 ≤ count ω ↔ ∃ t : Fin m → A,
        Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) ∧
        ∀ i, ω ∈ event (t i)) := by
  classical
  dsimp only
  let event := fun a => (fun ω (i : labels a) => sample i.1 ω) ⁻¹' test a
  let tupleEvent := fun t : Fin m → A =>
    if Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) then ⋂ i, event (t i) else ∅
  let X := fun t : Fin m → A => (tupleEvent t).indicator (fun _ => (1 : ℝ))
  change (∀ ω, 0 ≤ ∑ t, X t ω) ∧ Integrable (fun ω => ∑ t, X t ω) P ∧
    (∫ ω, ∑ t, X t ω ∂P) ≤ (∑ a, P.real (event a)) ^ m ∧ _
  have hE (a : A) : MeasurableSet (event a) :=
    (htest a).preimage (Measurable.of_eval fun i => hmeas i.1)
  have hM (t : Fin m → A) : MeasurableSet (tupleEvent t) := by
    dsimp [tupleEvent]
    split
    · exact MeasurableSet.iInter fun i => hE (t i)
    · exact MeasurableSet.empty
  have hInt (t : Fin m → A) : Integrable (X t) P := (integrable_const _).indicator (hM t)
  have hnn (t : Fin m → A) (ω : Ω) : 0 ≤ X t ω := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  refine ⟨fun _ => Finset.sum_nonneg fun _ _ => hnn _ _, integrable_finsetSum _ fun t _ => hInt t,
    ?_, ?_⟩
  · rw [integral_finsetSum _ fun t _ => hInt t]
    calc
      _ ≤ ∑ t : Fin m → A, ∏ i, P.real (event (t i)) := by
        apply Finset.sum_le_sum
        intro t _
        rw [show (∫ ω, X t ω ∂P) = P.real (tupleEvent t) by
          simp [X, integral_indicator (hM t)]]
        by_cases ht : Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b)))
        · have hh := measure_disjoint_cylinders hind hmeas (labels ∘ t) (fun i => test (t i))
            (fun i => htest (t i)) Finset.univ (fun a _ b _ hab => ht hab)
          simpa [tupleEvent, ht, event] using hh.le
        · simpa [tupleEvent, ht] using
            (Finset.prod_nonneg (s := Finset.univ) fun i _ => measureReal_nonneg (μ := P) (s := event (t i)))
      _ = _ := by
        rw [← Fintype.prod_sum (fun (_ : Fin m) a => P.real (event a))]
        simp [Finset.prod_const]
  · intro ω
    change 1 ≤ ∑ t, X t ω ↔ ∃ t : Fin m → A, Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) ∧
      ∀ i, ω ∈ event (t i)
    have hmem (t : Fin m → A) : ω ∈ tupleEvent t ↔
        Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) ∧ ∀ i, ω ∈ event (t i) := by
      by_cases hd : Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b)))
      · simp [tupleEvent, hd, Set.mem_iInter]
      · simp [tupleEvent, hd]
    constructor
    · intro h
      by_contra! hh
      have hz (t : Fin m → A) : X t ω = 0 := by
        apply indicator_of_notMem
        intro ht
        obtain ⟨i, hi⟩ := hh t ((hmem t).mp ht).1
        exact hi (((hmem t).mp ht).2 i)
      simp [hz] at h
      linarith
    · rintro ⟨t, ht, he⟩
      have hoe : X t ω = 1 := indicator_of_mem ((hmem t).mpr ⟨ht, he⟩) _
      simpa only [hoe] using Finset.single_le_sum (f := fun j => X j ω)
        (fun j _ => hnn j ω) (Finset.mem_univ t)


/-- Borel exceptional event for the disjoint-path bootstrap, simultaneously over the
deterministic endpoint list. Only the one-path probability sums are required. -/
theorem fan_disjoint_path_bad_event
    (C4 : ℕ) {Ω I A E : Type*} [MeasurableSpace Ω] [DecidableEq I] [Fintype A] [Fintype E]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ} (hN : 1 ≤ N)
    (hcard : (Fintype.card E : ℝ) ≤ N ^ (C4 : ℝ))
    {sample : I → Ω → CoulombR3.Section1.PhasePoint}
    (hind : iIndepFun sample P) (hmeas : ∀ i, Measurable (sample i))
    (labels : A → Finset I) (test : ∀ _ : E, ∀ a, Set (labels a → CoulombR3.Section1.PhasePoint))
    (htest : ∀ e a, MeasurableSet (test e a))
    (hpath : ∀ e, (∑ a, P.real ((fun ω (i : labels a) => sample i.1 ω) ⁻¹' test e a)) ≤
      N ^ (-(1 / 80 : ℝ))) :
    let bad : Set Ω := {ω | ∃ (e : E) (t : Fin (fanCount80 C4) → A),
      Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) ∧
      ∀ i, (fun j : labels (t i) => sample j.1 ω) ∈ test e (t i)}
    MeasurableSet bad ∧ P.real bad ≤ N ^ (-(2 : ℝ)) := by
  classical
  dsimp only
  let event := fun e a => (fun ω (i : labels a) => sample i.1 ω) ⁻¹' test e a
  let tupleEvent := fun (e : E) (t : Fin (fanCount80 C4) → A) =>
    if Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) then ⋂ i, event e (t i) else ∅
  let count := fun e ω => ∑ t, (tupleEvent e t).indicator (fun _ => (1 : ℝ)) ω
  have htuple (e : E) (t : Fin (fanCount80 C4) → A) : MeasurableSet (tupleEvent e t) := by
    dsimp [tupleEvent]
    split
    · exact MeasurableSet.iInter fun i => (htest e (t i)).preimage
        (Measurable.of_eval fun j => hmeas j.1)
    · exact MeasurableSet.empty
  have hUnion :
      {ω | ∃ (e : E) (t : Fin (fanCount80 C4) → A),
        Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) ∧
        ∀ i, (fun j : labels (t i) => sample j.1 ω) ∈ test e (t i)} =
      ⋃ e, ⋃ t, tupleEvent e t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    apply exists₂_congr
    intro e t
    by_cases ht : Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b)))
    · simp [tupleEvent, ht, event, Set.mem_iInter]
    · simp [tupleEvent, ht]
  refine ⟨hUnion ▸ ?_, ?_⟩
  · exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion (htuple e)
  have hb (e : E) := fan_disjoint_tuple_expectation hind hmeas labels (test e) (htest e) (fanCount80 C4)
  have hbad :=
    fan_disjoint_m_tuples_prob_le C4 hN hcard count (fun e => (hb e).1) (fun e => (hb e).2.1)
      (fun e => (hb e).2.2.1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
        (hpath e) _))
  convert hbad using 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun e => ((hb e).2.2.2 ω).symm

end CoulombR3.Section2
