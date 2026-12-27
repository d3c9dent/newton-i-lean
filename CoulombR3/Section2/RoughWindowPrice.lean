import CoulombR3.Section2.RoughBranchCost
open Set SimpleGraph MeasureTheory Filter
open scoped ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1

noncomputable def roughWindowPrice (L : ℝ≥0∞) (T δ K R : ℝ) :=
  let C := ENNReal.ofReal (257 * unitBallVolumeR3 * R ^ 2)
  L * ENNReal.ofReal (2*δ) * C + L * ENNReal.ofReal δ * C +
    L * ENNReal.ofReal (T+δ) * ENNReal.ofReal (257 * unitBallVolumeR3 * (K*δ)^2)

theorem rough_rest_le {V : Type*} [Fintype V] [DecidableEq V]
    (ν : V → Measure RoughPin) (M : ℝ≥0∞) (hm : 1 ≤ M) (mass : ∀ i, ν i univ ≤ M)
    (hc : Fintype.card V ≤ 300) (i : V) :
    ∏ j ∈ Finset.univ.erase i, ν j univ ≤ M^300 := by
  refine (Finset.prod_le_prod' (fun j _ => mass j)).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ hm ((Finset.card_le_univ _).trans hc)

theorem roughExcl_meas {V : Type*} [Fintype V] (path hard : Finset V) (T δ K : ℝ) :
    MeasurableSet (roughShortExcluded path hard T δ K) := by
  classical
  have hw : MeasurableSet (roughShortHardWindows T δ K) := by
    have ht : Measurable (Prod.fst : RoughPin → ℝ) := measurable_fst
    exact ((ht measurableSet_Icc).union (ht measurableSet_Icc)).union
      ((ht measurableSet_Icc).inter (measurable_snd.snd Metric.isClosed_closedBall.measurableSet))
  apply MeasurableSet.union
  · simp only [setOf_exists]
    refine MeasurableSet.iUnion fun i => ?_
    by_cases hi : i ∈ path
    · simp only [hi,true_and,setOf_exists]
      refine MeasurableSet.iUnion fun j => ?_
      by_cases h : j ∈ path ∧ j ≠ i
      · simp only [h.1,true_and,and_iff_right h.2]
        have mp (k : V) : Measurable (fun p : V → RoughPin => (p k).1) := (measurable_pi_apply k).fst
        exact measurableSet_le ((mp i).sub (mp j)).abs
          measurable_const
      · have ho : j ∉ path ∨ ¬ j ≠ i := not_and_or.mp h
        rcases ho with h|h <;> simp [h]
    · simp [hi]
  · exact MeasurableSet.iUnion fun i => (measurable_pi_apply i.val) hw

theorem rough_sum_le {I : Type*} [Fintype I] {n : ℕ} {a : I → ℝ≥0∞} {b : ℝ≥0∞}
    (h : Fintype.card I ≤ n) (hb : ∀ i, a i ≤ b) : ∑ i, a i ≤ ↑n * b := by
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul' (Nat.cast_le.mpr h) le_rfl

set_option maxHeartbeats 1200000 in
theorem rough_window_section {V : Type*} [Fintype V] [DecidableEq V]
    (ν : V → Measure RoughPin) [∀ i, IsFiniteMeasure (ν i)]
    (μ : V → Measure R3) [∀ i, IsProbabilityMeasure (μ i)]
    (free : V → Prop) [DecidablePred free] (fixed : {i // ¬free i} → RoughPin)
    (hc : Fintype.card (Subtype free) ≤ 300)
    {M L : ℝ≥0∞} (hm : 1 ≤ M) (mass : ∀ i, ν i univ ≤ M)
    {T a δ K R : ℝ} (hd : 0 < δ) (hk : 0 < K) (hr : 0 < R)
    (dom : ∀ x, free x → ν x ≤ L • (((volume : Measure ℝ).restrict (Icc (-a) T)).prod
      ((μ x).prod (roughPinVelocityLaw R)))) :
    let S := Finset.univ.filter free
    Measure.pi (fun x : Subtype free => ν x)
      (roughPinSection free fixed (roughShortExcluded S S T δ K)) ≤
      90300 * (roughWindowPrice L T δ K R * M^300) := by
  intro S
  let J := Subtype free
  let U : Finset J := Finset.univ
  have sub : roughPinSection free fixed (roughShortExcluded S S T δ K) ⊆
      roughShortExcluded U U T δ K := by
    intro p h
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => RoughPin) free
    let q := e.symm (p,fixed)
    have eq (i : J) : q i = p i :=
      congrArg (fun z : (J → RoughPin) × ({v // ¬free v} → RoughPin) => z.1 i)
        (e.apply_symm_apply (p,fixed))
    change q ∈ roughShortExcluded S S T δ K at h
    rcases h with ⟨i,hi,j,hj,hne,hij⟩|h
    · let x : J := ⟨i,(Finset.mem_filter.mp hi).2⟩
      let y : J := ⟨j,(Finset.mem_filter.mp hj).2⟩
      left
      exact ⟨x,Finset.mem_univ _,y,Finset.mem_univ _,fun h => hne (congrArg Subtype.val h),
        by rw [← eq,← eq]; exact hij⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      let x : J := ⟨i.val,(Finset.mem_filter.mp i.property).2⟩
      right
      refine mem_iUnion.mpr ⟨⟨x,Finset.mem_univ _⟩,?_⟩
      change p x ∈ roughShortHardWindows T δ K
      rw [← eq]
      exact hi
  let ρ := fun i : J => ν i.val
  have dom' (i : J) : ρ i ≤ L • volume.prod ((μ i.val).prod (roughPinVelocityLaw R)) := by
    let : IsFiniteMeasure (roughPinVelocityLaw R) :=
      ⟨(roughPinVelocityLaw_total hr).trans_lt ENNReal.ofReal_lt_top⟩
    refine (dom i i.property).trans ?_
    intro s
    exact mul_le_mul' le_rfl (Measure.le_iff'.mp (Measure.prod_mono
      (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Icc (-a) T))
      (le_refl ((μ i.val).prod (roughPinVelocityLaw R)))) s)
  refine (measure_mono sub).trans ((rough_short_excluded_product ρ U U hd hk hr
    (fun i => μ i.val) (fun _ => L) (fun i _ => dom' i)).trans ?_)
  have rest := rough_rest_le ρ M hm (fun i => mass i.val) hc
  rw [show (90300:ℝ≥0∞) = ↑(90000:ℕ) + ↑(300:ℕ) by norm_num,add_mul]
  apply add_le_add
  · apply rough_sum_le
    · refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans ?_
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul hc hc
    · intro i
      exact mul_le_mul' (le_trans le_self_add le_self_add) (rest _)
  · exact rough_sum_le ((Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hc)
      (fun i => mul_le_mul' le_rfl (rest _))
end CoulombR3.Section2
