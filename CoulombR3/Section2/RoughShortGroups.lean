import CoulombR3.Section2.RoughShortCover
import CoulombR3.Section2.RoughTreeVolume

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CoulombR3.Section2

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Ordered conditional integration allows the pin blocks to have
different numbers of coordinates. -/
theorem rough_ordered_dependent_fibers :
    ∀ {k : ℕ} {X : Fin k → Type u} [∀ i, MeasurableSpace (X i)] [∀ i, Nonempty (X i)]
      (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)] (cost : Fin k → ℝ≥0∞)
      (test : Fin k → Set (∀ i, X i)),
    (∀ i, MeasurableSet (test i)) →
    (∀ i x y, (∀ j, i ≤ j → x j = y j) → (x ∈ test i ↔ y ∈ test i)) →
    (∀ i x, μ i {z | Function.update x i z ∈ test i} ≤ cost i) →
    Measure.pi μ (⋂ i, test i) ≤ ∏ i, cost i := by
  classical
  intro k
  induction k with
  | zero =>
    intro X _ _ μ _ cost test _ _ _
    simpa only [Finset.univ_eq_empty,Finset.prod_empty,Measure.pi_empty_univ] using
      (measure_mono (μ := Measure.pi μ) (subset_univ (⋂ i, test i)))
  | succ k ih =>
    intro X _ _ μ _ cost test hm hdep hcost
    let e : (∀ i, X i) ≃ᵐ X 0 × (∀ j : Fin k, X j.succ) := MeasurableEquiv.piFinSuccAbove X 0
    let x₀ := Classical.choice (inferInstance : Nonempty (X 0))
    let restrict (y : ∀ i : Fin k, X i.succ) := e.symm (x₀,y)
    have hres : Measurable restrict := e.symm.measurable.comp (measurable_const.prodMk measurable_id)
    have he0 (z : X 0) (y : ∀ j : Fin k, X j.succ) : e.symm (z,y) 0 = z := by
      exact congrArg Prod.fst (e.apply_symm_apply (z,y))
    have hes (z : X 0) (y : ∀ j : Fin k, X j.succ) (j : Fin k) : e.symm (z,y) j.succ = y j := by
      exact congrArg (fun p => p.2 j) (e.apply_symm_apply (z,y))
    let prevTest (i : Fin k) := restrict ⁻¹' test i.succ
    have hp (i : Fin k) : MeasurableSet (prevTest i) := hres (hm _)
    have hd (i : Fin k) (x y : ∀ j : Fin k, X j.succ) (h : ∀ j, i ≤ j → x j = y j) :
        x ∈ prevTest i ↔ y ∈ prevTest i := by
      apply hdep i.succ (restrict x) (restrict y)
      intro j hj
      cases j using Fin.cases with
      | zero => have hh : i.val + 1 ≤ 0 := hj; omega
      | succ j => dsimp only [restrict]; rw [hes,hes]; exact h j (Fin.succ_le_succ_iff.mp hj)
    have hc (i : Fin k) (y : ∀ j : Fin k, X j.succ) :
        μ i.succ {z | Function.update y i z ∈ prevTest i} ≤ cost i.succ := by
      refine (measure_mono (fun z hz => ?_)).trans (hcost i.succ (restrict y))
      have he : restrict (Function.update y i z) = Function.update (restrict y) i.succ z := by
        funext j
        cases j using Fin.cases with
        | zero =>
          rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
          exact (he0 x₀ _).trans (he0 x₀ _).symm
        | succ j =>
          change e.symm (x₀,Function.update y i z) j.succ = Function.update (restrict y) i.succ z j.succ
          rw [hes]
          by_cases h : j = i
          · subst j
            simp
          · rw [Function.update_of_ne h,Function.update_of_ne (fun h' => h (Fin.succ_injective _ h'))]
            exact (hes x₀ y j).symm
      change Function.update (restrict y) i.succ z ∈ test i.succ
      exact he ▸ hz
    let prev := ⋂ i, prevTest i
    let test₀ := e.symm ⁻¹' test 0
    have hprev : MeasurableSet prev := MeasurableSet.iInter hp
    have ht₀ : MeasurableSet test₀ := e.symm.measurable (hm 0)
    have hfinite (y : ∀ j : Fin k, X j.succ) :
        μ 0 {z | (z,y) ∈ test₀} ≤ cost 0 := by
      refine (measure_mono (fun z hz => ?_)).trans (hcost 0 (restrict y))
      have he : e.symm (z,y) = Function.update (restrict y) 0 z := by
        funext j
        cases j using Fin.cases with
        | zero => rw [Function.update_self]; exact he0 z y
        | succ j =>
          rw [Function.update_of_ne (Fin.succ_ne_zero j)]
          exact (hes z y j).trans (hes x₀ y j).symm
      change Function.update (restrict y) 0 z ∈ test 0
      exact he ▸ hz
    have hsub : (⋂ i, test i) ⊆ e ⁻¹' (test₀ ∩ Prod.snd ⁻¹' prev) := by
      intro x hx
      have hx' := mem_iInter.mp hx
      refine ⟨by change e.symm (e x) ∈ test 0; rw [e.symm_apply_apply]; exact hx' 0, mem_iInter.mpr ?_⟩
      intro i
      apply (hdep i.succ x (restrict (e x).2) ?_).mp (hx' i.succ)
      intro j hj
      cases j using Fin.cases with
      | zero => have hh : i.val + 1 ≤ 0 := hj; omega
      | succ j =>
        have hEq := hes (e x).1 (e x).2 j
        rw [e.symm_apply_apply] at hEq
        exact hEq.trans (hes x₀ (e x).2 j).symm
    let ν := Measure.pi fun i : Fin k => μ i.succ
    let : IsFiniteMeasure ν := inferInstance
    have hsplit : MeasurePreserving e (Measure.pi μ) ((μ 0).prod ν) :=
      measurePreserving_piFinSuccAbove μ (0 : Fin (k+1))
    have hRe : Measure.pi μ (e ⁻¹' (test₀ ∩ Prod.snd ⁻¹' prev)) =
        (μ 0).prod ν (test₀ ∩ Prod.snd ⁻¹' prev) := by
      rw [← Measure.map_apply e.measurable (ht₀.inter (measurable_snd hprev)),hsplit.map_eq]
    have hh := ih (fun i : Fin k => μ i.succ) (fun i => cost i.succ) prevTest hp hd hc
    have hf := roughTree_fiber_step (μ 0) ν hprev ht₀ (fun y _ => hfinite y)
    have hp' := (measure_mono hsub).trans (hRe.le.trans (hf.trans (mul_le_mul' le_rfl hh)))
    rw [Fin.prod_univ_succ]
    exact hp'

/-- Regroup original pin factors by their disjoint blocks. Every block
has exactly the product of its original pin marginals. -/
theorem roughPin_uncurry_preserves {I : Type*} [Fintype I]
    {J : I → Type*} [∀ i, Fintype (J i)] (ν : (Σ i, J i) → Measure RoughPin)
    [∀ j, IsFiniteMeasure (ν j)] :
    MeasurePreserving (Sigma.uncurry : (∀ i, J i → RoughPin) → (Σ i, J i) → RoughPin)
      (Measure.pi fun i => Measure.pi fun j => ν ⟨i,j⟩) (Measure.pi ν) := by
  let e := (MeasurableEquiv.piCurry (fun i (j : J i) => RoughPin)).symm
  have he : Measurable (Sigma.uncurry : (∀ i, J i → RoughPin) → (Σ i, J i) → RoughPin) := e.measurable
  refine ⟨he,(Measure.pi_eq fun s hs => ?_).symm⟩
  have hset : Sigma.uncurry ⁻¹' Set.pi univ s =
      Set.pi univ (fun i => Set.pi univ (fun j => s ⟨i,j⟩)) := by
    ext x
    simp only [mem_preimage,mem_univ_pi,Sigma.forall]
    rfl
  rw [Measure.map_apply he (MeasurableSet.pi countable_univ (fun j _ => hs j)),hset,Measure.pi_pi]
  simp only [Measure.pi_pi,Fintype.prod_sigma]

/-- The whole-tree short-path volume after deterministic deepest-first
ordering and disjoint regrouping of the original pin coordinates.
The last block can contain the untested pins, with its unrestricted
mass as its conditional cost. -/
theorem rough_short_packed_product_bound {V : Type*} [Fintype V] {k : ℕ}
    {J : Fin k → Type*} [∀ i, Fintype (J i)]
    (index : (Σ i, J i) ≃ V) (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (test : Fin k → Set (V → RoughPin)) (hm : ∀ i, MeasurableSet (test i))
    (cost : Fin k → ℝ≥0∞)
    (hdep : ∀ i p q, (∀ j, i ≤ j → ∀ x : J j, p (index ⟨j,x⟩) = q (index ⟨j,x⟩)) →
      (p ∈ test i ↔ q ∈ test i))
    (hf : ∀ (i : Fin k) (p : V → RoughPin),
      (Measure.pi fun j : J i => ν (index ⟨i,j⟩))
        {z | (fun v => if h : (index.symm v).1 = i then
          z (h ▸ (index.symm v).2) else p v) ∈ test i} ≤ cost i) :
    Measure.pi ν (⋂ i, test i) ≤ ∏ i, cost i := by
  classical
  let μ (i : Fin k) := Measure.pi fun j : J i => ν (index ⟨i,j⟩)
  let read (x : ∀ i, J i → RoughPin) (v : V) := Sigma.uncurry x (index.symm v)
  have he0 := (measurePreserving_piCongrLeft ν index).comp
    (roughPin_uncurry_preserves (fun j => ν (index j)))
  have he : MeasurePreserving read (Measure.pi μ) (Measure.pi ν) := by
    convert he0 using 1
    funext x v
    obtain ⟨j,rfl⟩ := index.surjective v
    unfold read Function.comp
    rw [index.symm_apply_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  let T (i : Fin k) := read ⁻¹' test i
  have hd (i : Fin k) (x y : ∀ j, J j → RoughPin) (h : ∀ j, i ≤ j → x j = y j) :
      x ∈ T i ↔ y ∈ T i := by
    apply hdep i (read x) (read y)
    intro j hj z
    unfold read
    rw [index.symm_apply_apply]
    exact congrFun (h j hj) z
  have hcond (i : Fin k) (x : ∀ j, J j → RoughPin) :
      μ i {z | Function.update x i z ∈ T i} ≤ cost i := by
    refine (measure_mono (fun z hz => ?_)).trans (hf i (read x))
    have hp (v : V) : read (Function.update x i z) v =
        if h : (index.symm v).1 = i then z (h ▸ (index.symm v).2) else read x v := by
      unfold read Sigma.uncurry
      generalize index.symm v = j
      obtain ⟨l,l'⟩ := j
      by_cases h : l = i
      · subst l
        simp
      · simp [h,Function.update_of_ne h]
    change read (Function.update x i z) ∈ test i at hz
    change (fun v => if h : (index.symm v).1 = i then
      z (h ▸ (index.symm v).2) else read x v) ∈ test i
    rwa [funext hp] at hz
  have hb := rough_ordered_dependent_fibers μ cost T (fun i => he.measurable (hm i)) hd hcond
  have hr : read ⁻¹' (⋂ i, test i) = ⋂ i, T i := preimage_iInter
  rw [← hr, he.measure_preimage (MeasurableSet.iInter hm).nullMeasurableSet] at hb
  exact hb

end CoulombR3.Section2
