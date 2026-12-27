import CoulombR3.Section3.PinsBox
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 1200000

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
 


def stampFibre (P : (ConnStampedSubgraph G (Fin m)) → Prop) (H : G.Subgraph) :=
  Finset.univ.filter fun X : (ConnStampedSubgraph G (Fin m)) => P X ∧ X.1.sub = H

def retained (P : (ConnStampedSubgraph G (Fin m)) → Prop) (κ : Sym2 V → ℝ → Fin m) (E : Sym2 V → Set ℝ)
    (H : G.Subgraph) := ⋃ X ∈ stampFibre P H, box κ E X

def rankH (F : Finset (Sym2 V)) (H : G.Subgraph) :=
  H.edgeSet.ncard + 1 + (H.edgeSet ∩ (F : Set (Sym2 V))).ncard - H.verts.ncard

def outerWeight (F : Finset (Sym2 V)) (a : ℕ → ℝ) (M : ℝ) (w : Sym2 V → ℝ) (H : G.Subgraph) :=
  a (rankH F H) * capFactor M w H

variable {κ : Sym2 V → ℝ → Fin m} {E : Sym2 V → Set ℝ}
  {μ : Sym2 V → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]
  {P : (ConnStampedSubgraph G (Fin m)) → Prop} {H : G.Subgraph}

lemma stampFibre_mem {X : (ConnStampedSubgraph G (Fin m))} : X ∈ stampFibre P H ↔ P X ∧ X.1.sub = H := by simp [stampFibre]

lemma retained_mass (mk : ∀ e l, MeasurableSet {t | κ e t = l})
    (me : ∀ e, MeasurableSet (E e)) (P : (ConnStampedSubgraph G (Fin m)) → Prop) (H : G.Subgraph) :
    (timeProduct μ H).real (retained P κ E H) =
    ∑ X ∈ stampFibre P H, edgeWeightProd (binMass G μ κ) X.1 * assigned29 μ κ E X := by
  have h : Set.PairwiseDisjoint (↑(stampFibre P H) : Set (ConnStampedSubgraph G (Fin m))) (box κ E) := by
    intro X hx Y hy n
    exact distinguish ((stampFibre_mem.mp hx).2.trans (stampFibre_mem.mp hy).2.symm) n
  rw [retained,measureReal_biUnion_finset h (fun X _ => box_meas mk me X)]
  apply Finset.sum_congr rfl
  intro X hx
  rw [box_eq mk,(stampFibre_mem.mp hx).2]

lemma lift_mass (D : Finset (Sym2 V)) (sub : (↑D : Set (Sym2 V)) ⊆ H.edgeSet)
    (Q : Sym2 V → Set ℝ) (pos : ∀ e ∈ G.edgeSet, 0 < (μ e).real univ)
    (mass : ∀ e ∈ D, (μ e).real univ ≤ 40 * (μ e).real (Q e)) {T : Set (Sym2 V → ℝ)}
    (lift : ∀ X ∈ stampFibre P H, ∀ x ∈ box κ E X, ∀ y, (∀ i ∈ D, y i ∈ Q i) →
      mix D (x,y) ∈ T) :
    (timeProduct μ H).real (retained P κ E H) ≤ 40^H.edgeSet.ncard * (timeProduct μ H).real T := by
  have m (e) (he : e ∈ D) : along H μ e = μ e := by simp [along,sub he]
  have card : D.card ≤ H.edgeSet.ncard := by
    simpa using Set.ncard_le_ncard sub
  have u := resample (along H μ) D Q
    (fun i hi => by rw [m _ hi]; exact mass i hi)
    (fun i hi => by rw [m _ hi]; exact pos _ (H.edgeSet_subset (sub hi)))
    (S:=retained P κ E H) (measurableSet_toMeasurable (timeProduct μ H) T)
    (fun x hx y hy => by
      obtain ⟨X,hX,hx⟩ := mem_iUnion₂.mp hx
      exact subset_toMeasurable _ _ (lift X hX x hx y hy))
  change _ ≤ _ * (timeProduct μ H).real _ at u
  rw [measureReal_def (μ:=timeProduct μ H) (s:=toMeasurable _ _), measure_toMeasurable] at u
  exact u.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) card)
    ENNReal.toReal_nonneg)

lemma stampFibre_bill {M c B L : ℝ} (hl : 0 ≤ L)
    (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ) (a : ℕ → ℝ) (ha : ∀ g, 0 ≤ a g)
    (w : Sym2 V → ℝ) (mk : ∀ e l, MeasurableSet {t | κ e t = l})
    (me : ∀ e, MeasurableSet (E e)) (P : (ConnStampedSubgraph G (Fin m)) → Prop) (H : G.Subgraph) :
    let W := weightP (G:=G) M c B L w (binMass G μ κ)
    let Z := selectionZ F A R a W
    ∑ X ∈ stampFibre P H, Z * (selectionMass F A R a W X * assigned29 μ κ E X) ≤
      outerWeight F a M w H * (timeProduct μ H).real (retained P κ E H) := by
  intro W Z
  rw [retained_mass mk me,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro X hx
  rw [← (stampFibre_mem.mp hx).2,outerWeight]
  change Z * _ ≤ a (stampedRank F X.1) * _ * _
  have z : 0 ≤ edgeWeightProd (binMass G μ κ) X.1 * assigned29 μ κ E X := by
    rw [box_eq mk]
    exact measureReal_nonneg
  have m := (capFactor_pos M w X.1.sub).le
  have nn := mul_nonneg (mul_nonneg (ha (stampedRank F X.1)) m) z
  rw [selectionMass]
  split
  · by_cases n : Z = 0
    · rw [n,zero_mul]; exact nn
    change Z * ((a _ * W X / Z) * _) ≤ _
    rw [← mul_assoc,mul_div_cancel₀ _ n]
    unfold W weightP
    have h : 0 ≤ penaltyS c B L X.1 := by unfold penaltyS; positivity
    apply le_trans _ (mul_le_of_le_one_left nn (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)))
    exact le_of_eq (by ring)
  rw [zero_mul,mul_zero]
  exact nn

end
end CoulombR3.Section3.Pins
