import CoulombR3.Section2.RoughRotation
import CoulombR3.Section2.RoughCutDensity

/-! Conditional integration and the decay factor in the whole-tree estimate. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CoulombR3.Section2

/-- Removing a block of pins whose fiber has bounded mass, while
retaining tests depending only on the other blocks. -/
theorem roughTree_fiber_step {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {retained : Set Y} {test : Set (X × Y)} (hretained : MeasurableSet retained)
    (htest : MeasurableSet test) {cost : ℝ≥0∞}
    (hfiber : ∀ y ∈ retained, μ {x | (x,y) ∈ test} ≤ cost) :
    (μ.prod ν) (test ∩ Prod.snd ⁻¹' retained) ≤ cost * ν retained := by
  rw [Measure.prod_apply_symm (htest.inter (measurable_snd hretained))]
  have h : MeasurableSet retained := hretained
  rw [← setLIntegral_const (μ := ν) retained cost, ← lintegral_indicator h]
  apply lintegral_mono
  intro y
  change μ ((fun x => (x, y)) ⁻¹' (test ∩ Prod.snd ⁻¹' retained)) ≤ retained.indicator (fun _ => cost) y
  by_cases hy : y ∈ retained
  · rw [indicator_of_mem hy]
    have hs : (fun x => (x, y)) ⁻¹' (test ∩ Prod.snd ⁻¹' retained) ⊆
        {x | (x, y) ∈ test} := fun _ hx => hx.1
    exact (measure_mono hs).trans (hfiber y hy)
  · rw [indicator_of_notMem hy]
    have heq : (fun x => (x,y)) ⁻¹' (test ∩ Prod.snd ⁻¹' retained) = (∅ : Set X) :=
      eq_empty_iff_forall_notMem.mpr (fun _ hx => hy hx.2)
    rw [heq, measure_empty]

/-- An ordered plan for integrating a measurable pin event. The conditional
cost at a step can depend on the frozen later coordinates through its
test, but the bound is uniform over them. -/
def RoughMeasuredFiberBounds {X : Type*} [MeasurableSpace X] :
    (k : ℕ) → (Fin k → Measure X) → (Fin k → ℝ≥0∞) → Set (Fin k → X) → Prop
  | 0, _, _, _ => True
  | k+1, μ, costs, E =>
      ∃ (prev : Set (Fin k → X)) (test : Set (X × (Fin k → X))),
        MeasurableSet prev ∧ MeasurableSet test ∧
        RoughMeasuredFiberBounds k (fun j => μ (Fin.succAbove 0 j))
          (fun j => costs (Fin.succAbove 0 j)) prev ∧
        (∀ y ∈ prev, μ 0 {x | (x,y) ∈ test} ≤ costs 0) ∧
        E ⊆ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => X) 0) ⁻¹'
          (test ∩ Prod.snd ⁻¹' prev)

set_option maxHeartbeats 1000000 in
theorem roughTree_measure_le_fiber_product {X : Type*} [MeasurableSpace X] :
    ∀ {k : ℕ} (μ : Fin k → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (costs : Fin k → ℝ≥0∞) (E : Set (Fin k → X)),
    RoughMeasuredFiberBounds k μ costs E → Measure.pi μ E ≤ ∏ i, costs i := by
  intro k
  induction k with
  | zero =>
    intro μ _ costs E _
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, Measure.pi_empty_univ] using
      (measure_mono (μ := Measure.pi μ) (subset_univ E))
  | succ k ih =>
    intro μ _ costs E h
    obtain ⟨prev, test, hp, ht, hprev, hfiber, hsub⟩ := h
    let F := test ∩ Prod.snd ⁻¹' prev
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => X) 0
    let ν : Measure (Fin k → X) := Measure.pi fun j => μ (Fin.succAbove 0 j)
    let : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
    have he := measurePreserving_piFinSuccAbove μ (0 : Fin (k+1))
    have hm : MeasurableSet F := ht.inter (measurable_snd hp)
    have hprod := roughTree_fiber_step (μ 0) ν hp ht hfiber
    have hprev' := ih (fun j => μ (Fin.succAbove 0 j)) _ prev hprev
    have hfirst : Measure.pi μ E ≤ (μ 0).prod ν F := by
      refine (measure_mono hsub).trans_eq ?_
      change Measure.pi μ (e ⁻¹' F) = _
      rw [← Measure.map_apply e.measurable hm, he.map_eq]
    exact (hfirst.trans (hprod.trans (mul_le_mul' le_rfl hprev'))).trans_eq
      ((Fin.prod_univ_succAbove costs 0).symm)

/-- Incorporate the small factors on the selected groups and the total
mass factors on all the remaining groups. -/
theorem roughTree_selected_group_decay {X : Type*} [MeasurableSpace X] {k r : ℕ} {N C : ℝ}
    (hN : 1 ≤ N) (hC : 0 ≤ C)
    (μ : Fin k → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (chosen : Finset (Fin k)) (hr : r ≤ chosen.card)
    (E : Set (Fin k → X))
    (hfiber : RoughMeasuredFiberBounds k μ
      (fun i => ENNReal.ofReal (C * if i ∈ chosen then (roughDelta N) ^ (1/2 : ℝ) else 1)) E) :
    Measure.pi μ E ≤ ENNReal.ofReal (C ^ k * N ^ (-roughD0 * r)) := by
  classical
  have hNp : 0 < N := zero_lt_one.trans_le hN
  let δ := roughDelta N
  let c := δ ^ (1/2 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hNp _
  have hδ' : δ ≤ 1 := by
    unfold δ roughDelta
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN
      (show -(1/3000 : ℝ) ≤ 0 by norm_num)
  have hc : 0 ≤ c := Real.rpow_nonneg hδ.le _
  have hc' : c ≤ 1 := Real.rpow_le_one hδ.le hδ' (by norm_num)
  refine (roughTree_measure_le_fiber_product μ _ E hfiber).trans ?_
  have hprod : (∏ i : Fin k, ENNReal.ofReal (C * if i ∈ chosen then c else 1)) =
      ENNReal.ofReal (C ^ k * c ^ chosen.card) := by
    rw [← ENNReal.ofReal_prod_of_nonneg]
    · congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      exact congrArg Finset.card (by ext i; simp)
    · intro i _
      by_cases hi : i ∈ chosen <;> simp only [hi, ite_true, ite_false, mul_one] <;> positivity
  change (∏ i : Fin k, ENNReal.ofReal (C * if i ∈ chosen then c else 1)) ≤ _
  rw [hprod]
  apply ENNReal.ofReal_le_ofReal
  have hpow : c ^ r = δ ^ ((r : ℝ) / 2) := by
    unfold c
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    congr 1
    ring
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one hc hc' hr).trans (hpow.le.trans (rough_groups_decay hN))) (by positivity)

set_option maxHeartbeats 1400000 in
/-- Once the pin groups have been ordered, tests that are unchanged by
modifying any earlier group can be integrated in that order. -/
theorem roughTree_fiber_order_of_independence {X : Type*} [MeasurableSpace X] [Nonempty X] :
    ∀ {k : ℕ} (μ : Fin k → Measure X) (cost : Fin k → ℝ≥0∞)
      (test : Fin k → Set (Fin k → X)),
    (∀ i, MeasurableSet (test i)) →
    (∀ i x y, (∀ j, i ≤ j → x j = y j) → (x ∈ test i ↔ y ∈ test i)) →
    (∀ i x, μ i {z | Function.update x i z ∈ test i} ≤ cost i) →
    RoughMeasuredFiberBounds k μ cost (⋂ i, test i) := by
  classical
  intro k
  induction k with
  | zero =>
    intro μ cost test hm hdep hcost
    trivial
  | succ k ih =>
    intro μ cost test hm hdep hcost
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => X) 0
    let x₀ : X := Classical.choice (inferInstance : Nonempty X)
    let restrict (y : Fin k → X) := e.symm (x₀, y)
    have hres : Measurable restrict := e.symm.measurable.comp (measurable_const.prodMk measurable_id)
    have he0 (z : X) (y : Fin k → X) : e.symm (z, y) 0 = z := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hes (z : X) (y : Fin k → X) (j : Fin k) : e.symm (z, y) j.succ = y j := by
      rw [← show Fin.succAbove 0 j = j.succ from congrFun Fin.succAbove_zero j]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    let prevTest (i : Fin k) := restrict ⁻¹' test i.succ
    have hp (i : Fin k) : MeasurableSet (prevTest i) := hres (hm _)
    have hd (i : Fin k) (x y : Fin k → X) (h : ∀ j, i ≤ j → x j = y j) :
        x ∈ prevTest i ↔ y ∈ prevTest i := by
      apply hdep i.succ (restrict x) (restrict y)
      intro j hj
      cases j using Fin.cases with
      | zero => have hh : i.val + 1 ≤ 0 := hj; omega
      | succ j => dsimp [restrict]; rw [hes, hes]; exact h j (Fin.succ_le_succ_iff.mp hj)
    have hc (i : Fin k) (y : Fin k → X) :
        μ i.succ {z | Function.update y i z ∈ prevTest i} ≤ cost i.succ := by
      refine (measure_mono (fun z hz => ?_)).trans (hcost i.succ (restrict y))
      have he : restrict (Function.update y i z) = Function.update (restrict y) i.succ z := by
        funext j
        cases j using Fin.cases with
        | zero =>
          rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
          exact (he0 x₀ _).trans (he0 x₀ _).symm
        | succ j =>
          change e.symm (x₀, Function.update y i z) j.succ = Function.update (restrict y) i.succ z j.succ
          rw [hes]
          by_cases h : j = i
          · subst j
            simp
          · rw [Function.update_of_ne h, Function.update_of_ne (fun heq => h (Fin.succ_injective _ heq))]
            exact (hes x₀ y j).symm
      change Function.update (restrict y) i.succ z ∈ test i.succ
      exact he ▸ hz
    let test₀ := e.symm ⁻¹' test 0
    refine ⟨⋂ i, prevTest i, test₀, MeasurableSet.iInter hp, e.symm.measurable (hm 0), ?_, ?_, ?_⟩
    · simpa only [Fin.succAbove_zero] using ih (fun j => μ j.succ) (fun j => cost j.succ) prevTest hp hd hc
    · intro y _
      refine (measure_mono (fun z hz => ?_)).trans (hcost 0 (restrict y))
      have he : e.symm (z, y) = Function.update (restrict y) 0 z := by
        funext j
        cases j using Fin.cases with
        | zero => simp [he0]
        | succ j =>
          rw [Function.update_of_ne (Fin.succ_ne_zero j)]
          exact (hes z y j).trans (hes x₀ y j).symm
      change Function.update (restrict y) 0 z ∈ test 0
      exact he ▸ hz
    · intro x hx
      have hx' := mem_iInter.mp hx
      refine ⟨by change e.symm (e x) ∈ test 0; simpa using hx' 0, mem_iInter.mpr ?_⟩
      intro i
      apply (hdep i.succ x (restrict (e x).2) ?_).mp (hx' i.succ)
      intro j hj
      cases j using Fin.cases with
      | zero => have hh : i.val + 1 ≤ 0 := hj; omega
      | succ j =>
        rw [show x = e.symm (e x) from (e.symm_apply_apply x).symm]
        exact (hes (e x).1 (e x).2 j).trans (hes x₀ (e x).2 j).symm

end CoulombR3.Section2
