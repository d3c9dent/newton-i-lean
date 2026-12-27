import CoulombR3.Section2.RoughPinVolume

open Set MeasureTheory
open scoped ENNReal BigOperators
open CoulombR3.Section1

namespace CoulombR3.Section2

variable {V : Type*} [Fintype V]

/-- Reassemble the pins after fixing the values on a subset of the tree.
The fixed root phase is an external parameter of the event. -/
noncomputable def roughPinSection (free : V → Prop) [DecidablePred free]
    (fixed : {v // ¬ free v} → RoughPin) (E : Set (V → RoughPin)) :
    Set (Subtype free → RoughPin) :=
  (fun pins => (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => RoughPin) free).symm
    (pins, fixed)) ⁻¹' E

/-- The exact Fubini formula for any subset of pins, using the original
marginal on each free pin. -/
theorem roughPi_apply_sections (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (free : V → Prop) [DecidablePred free] {E : Set (V → RoughPin)} (hE : MeasurableSet E) :
    Measure.pi ν E =
      ∫⁻ fixed, Measure.pi (fun v : Subtype free => ν v) (roughPinSection free fixed E)
        ∂(Measure.pi fun v : {v // ¬ free v} => ν v) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => RoughPin) free
  have hp := measurePreserving_piEquivPiSubtypeProd ν free
  have hm := e.symm.measurable hE
  have he : Measure.pi ν E = (Measure.map e (Measure.pi ν)) (e.symm ⁻¹' E) := by
    rw [Measure.map_apply e.measurable hm, ← preimage_comp]
    simp
  rw [he, hp.map_eq, Measure.prod_apply_symm hm]
  rfl

/-- Fixing pins to prescribed values is exactly replacing their marginals by
Dirac measures, so bounds using the original free marginals apply to every
prescribed configuration. -/
theorem roughPi_apply_fixed (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (free : V → Prop) [DecidablePred free] (fixed : {v // ¬ free v} → RoughPin)
    {E : Set (V → RoughPin)} (hE : MeasurableSet E) :
    Measure.pi (fun v => if h : free v then ν v else Measure.dirac (fixed ⟨v, h⟩)) E =
      Measure.pi (fun v : Subtype free => ν v) (roughPinSection free fixed E) := by
  let μ (v : V) : Measure RoughPin :=
    if h : free v then ν v else Measure.dirac (fixed ⟨v, h⟩)
  let : ∀ v, IsFiniteMeasure (μ v) := fun v => by
    by_cases h : free v
    · simp only [μ, dite_eq_left h]
      infer_instance
    · simp only [μ, dite_eq_right h]
      infer_instance
  have hfree : (fun v : Subtype free => μ v) = fun v : Subtype free => ν v := by
    funext v
    simp [μ, v.property]
  have hfixed : (fun v : {v // ¬ free v} => μ v) = fun v => Measure.dirac (fixed v) := by
    funext v
    simp [μ, v.property]
  have hdirac : Measure.pi (fun v => Measure.dirac (fixed v)) = Measure.dirac fixed := by
    apply Measure.pi_eq
    intro S hS
    classical
    rw [Measure.dirac_apply' _ (MeasurableSet.pi countable_univ fun v _ => hS v)]
    by_cases h : ∀ v, fixed v ∈ S v
    · simp [h, Measure.dirac_apply', hS]
    · obtain ⟨v, hv⟩ := not_forall.mp h
      rw [indicator_of_notMem (show fixed ∉ Set.pi univ S from mt Set.mem_univ_pi.mp h)]
      exact (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Measure.dirac_apply', hS, hv])).symm
  change Measure.pi μ E = _
  rw [roughPi_apply_sections μ free hE, hfree, hfixed, hdirac, lintegral_dirac]

set_option maxHeartbeats 500000 in
/-- Time separation is tested on free pins. The mass lost to a close
pair is a single time window times the original mass of every other pin. -/
theorem roughPi_close_times (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    [DecidableEq V] {i j : V} (hij : j ≠ i) {δ : ℝ} (cost : ℝ≥0∞)
    (hcost : ∀ t : ℝ, ν i {p | p.1 ∈ Icc (t - δ) (t + δ)} ≤ cost) :
    Measure.pi ν {pins | |(pins i).1 - (pins j).1| ≤ δ} ≤
      cost * ∏ v ∈ Finset.univ.erase i, ν v univ := by
  let free (v : V) : Prop := v = i
  let : DecidablePred free := fun v => inferInstanceAs (Decidable (v = i))
  let : Fintype (Subtype free) := Subtype.fintype free
  let E : Set (V → RoughPin) := {pins | |(pins i).1 - (pins j).1| ≤ δ}
  have hE : MeasurableSet E :=
    measurableSet_le (((measurable_fst.comp (measurable_pi_apply i)).sub
      (measurable_fst.comp (measurable_pi_apply j))).abs) measurable_const
  change Measure.pi ν E ≤ _
  rw [roughPi_apply_sections ν free hE]
  calc
    _ ≤ ∫⁻ _fixed : ({v // ¬ free v} → RoughPin), cost ∂(Measure.pi fun v : {v // ¬ free v} => ν v) := by
      apply lintegral_mono
      intro fixed
      let d : Subtype free := ⟨i, rfl⟩
      let S : Set RoughPin := {p | p.1 ∈ Icc ((fixed ⟨j, hij⟩).1 - δ)
        ((fixed ⟨j, hij⟩).1 + δ)}
      have hS : MeasurableSet S := measurable_fst measurableSet_Icc
      have hsec : roughPinSection free fixed E = Function.eval d ⁻¹' S := by
        ext pins
        let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => RoughPin) free
        let z := e.symm (pins, fixed)
        have hf : z i = pins d :=
          congrArg (fun pair : (Subtype free → RoughPin) × ({v // ¬ free v} → RoughPin) =>
            pair.1 d) (e.apply_symm_apply (pins, fixed))
        have hg : z j = fixed ⟨j, hij⟩ :=
          congrArg (fun pair : (Subtype free → RoughPin) × ({v // ¬ free v} → RoughPin) =>
            pair.2 ⟨j, hij⟩) (e.apply_symm_apply (pins, fixed))
        change |(z i).1 - (z j).1| ≤ δ ↔ (pins d).1 ∈
          Icc ((fixed ⟨j, hij⟩).1 - δ) ((fixed ⟨j, hij⟩).1 + δ)
        rw [hf, hg, abs_le, mem_Icc]
        constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      dsimp only []
      rw [hsec, ← Measure.map_apply (measurable_pi_apply d) hS, Measure.pi_map_eval]
      have hEr : (Finset.univ : Finset (Subtype free)).erase d = ∅ := by
        ext v
        have heq : v = d := Subtype.ext (show v.val = i from v.property)
        subst v
        simp
      rw [hEr, Finset.prod_empty, one_smul]
      exact hcost _
    _ = _ := by
      rw [lintegral_const, Measure.pi_univ]
      exact congrArg (cost * ·) (Finset.prod_subtype (Finset.univ.erase i)
        (p := fun v : V => ¬ free v) (by intro v; simp [free]) (fun v => ν v univ)).symm

/-- Union of the short-path close-time exclusions. Summing over ordered
pairs only enlarges the bound. Each summand pays at just one edge. -/
theorem roughPi_path_close_times (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    [DecidableEq V] (path : Finset V) {δ : ℝ} (cost : V → ℝ≥0∞)
    (hcost : ∀ i ∈ path, ∀ t : ℝ, ν i {p | p.1 ∈ Icc (t - δ) (t + δ)} ≤ cost i) :
    Measure.pi ν {pins | ∃ i ∈ path, ∃ j ∈ path, j ≠ i ∧ |(pins i).1 - (pins j).1| ≤ δ} ≤
      ∑ ij : {ij : V × V // ij.1 ∈ path ∧ ij.2 ∈ path ∧ ij.2 ≠ ij.1},
        cost ij.val.1 * ∏ v ∈ Finset.univ.erase ij.val.1, ν v univ := by
  let P := {ij : V × V // ij.1 ∈ path ∧ ij.2 ∈ path ∧ ij.2 ≠ ij.1}
  let S (ij : P) : Set (V → RoughPin) := {pins | |(pins ij.val.1).1 - (pins ij.val.2).1| ≤ δ}
  have hcover : {pins | ∃ i ∈ path, ∃ j ∈ path, j ≠ i ∧ |(pins i).1 - (pins j).1| ≤ δ}
      ⊆ ⋃ ij, S ij := by
    rintro pins ⟨i, hi, j, hj, hne, ht⟩
    exact mem_iUnion.mpr ⟨⟨(i,j), hi,hj,hne⟩, ht⟩
  refine (measure_mono hcover).trans ((measure_iUnion_fintype_le _ S).trans ?_)
  exact Finset.sum_le_sum fun ij _ =>
    roughPi_close_times ν ij.property.2.2 (cost ij.val.1) (hcost _ ij.property.1)

/-- The exceptional hard pins in Part I are covered by two boundary-time
windows and one small-velocity window. No regularity of the hard forcing
is needed for this outer-measure estimate. -/
theorem roughHard_bad_pin {ν : Measure RoughPin} {μ : Measure R3} [IsProbabilityMeasure μ]
    {A : ℝ≥0∞} {C K T δ : ℝ} (hC : 0 < C) (hK : 0 < K) (hδ : 0 < δ)
    (hν : ν ≤ A • volume.prod (μ.prod (roughPinVelocityLaw C)))
    (Q : RoughPin → ℝ) {E : Set RoughPin}
    (hdata : ∀ p ∈ E, p.1 ∈ Icc (-δ) T ∧ ‖p.2.2‖ ≤ K * Q p)
    (hbad : ∀ p ∈ E, p.1 ∉ Icc δ (T - δ) ∨ Q p < δ) :
    ν E ≤ A * ENNReal.ofReal (2 * δ) * ENNReal.ofReal (257 * unitBallVolumeR3 * C ^ 2) +
      A * ENNReal.ofReal δ * ENNReal.ofReal (257 * unitBallVolumeR3 * C ^ 2) +
      A * ENNReal.ofReal (T + δ) * ENNReal.ofReal (257 * unitBallVolumeR3 * (K * δ) ^ 2) := by
  let L : Set RoughPin := {p | p.1 ∈ Icc (-δ) δ}
  let R : Set RoughPin := {p | p.1 ∈ Icc (T - δ) T}
  let U : Set RoughPin := {p | p.1 ∈ Icc (-δ) T ∧ p.2.2 ∈ Metric.closedBall 0 (K * δ)}
  have hsub : E ⊆ (L ∪ R) ∪ U := by
    intro p hp
    obtain ⟨ht, hu⟩ := hdata p hp
    rcases hbad p hp with h | h
    · left
      by_cases hlo : p.1 < δ
      · exact Or.inl ⟨ht.1, hlo.le⟩
      · exact Or.inr ⟨le_of_not_ge (fun hhi => h ⟨le_of_not_gt hlo, hhi⟩), ht.2⟩
    · right
      exact ⟨ht, mem_closedBall_zero_iff.mpr
        (hu.trans (mul_le_mul_of_nonneg_left h.le hK.le))⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_
  · simpa only [L, show δ - -δ = 2 * δ by ring] using
      roughPin_time_window (a := -δ) (b := δ) hC hν
  · simpa only [R, show T - (T - δ) = δ by ring] using
      roughPin_time_window (a := T - δ) (b := T) hC hν
  · simpa only [U, sub_neg_eq_add] using
      roughPin_velocity_window (a := -δ) (b := T) hC (mul_pos hK hδ) 0 hν

end CoulombR3.Section2
