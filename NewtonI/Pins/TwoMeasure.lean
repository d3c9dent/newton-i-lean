import CoulombR3.Section3.PinsProjection
import NewtonI.Pins.Width

open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2000000

variable {ι : Type} [Fintype ι]

/-- Product resampling when the replacement coordinates are drawn from a
second family of measures. Unchanged coordinates keep the original law. -/
lemma mix_law_two (μ μ' : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (μ' i)]
    (D : Finset ι) (hsame : ∀ i, i ∉ D → μ' i = μ i)
    (hmass : ∀ i ∈ D, (μ' i).real univ = (μ i).real univ) :
    MeasurePreserving (mix D) ((Measure.pi μ).prod (Measure.pi (draw μ')))
      (Measure.pi μ') := by
  have meas : Measurable (mix D) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ D <;> simp [mix, hi] <;> fun_prop
  refine ⟨meas, (Measure.pi_eq ?_).symm⟩
  intro S hS
  let A := fun i => if i ∈ D then univ else S i
  let B := fun i => if i ∈ D then S i else univ
  have eq : mix D ⁻¹' univ.pi S = univ.pi A ×ˢ univ.pi B := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod, A, B, mix]
    constructor
    · intro h
      constructor <;> intro i <;> specialize h i <;> by_cases a₀ : i ∈ D <;> simp_all
    · rintro ⟨a, b⟩ i
      specialize a i
      specialize b i
      by_cases a₀ : i ∈ D <;> simp_all
  rw [Measure.map_apply meas (MeasurableSet.pi countable_univ (fun i _ => hS i)),
    eq, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ D
  · have hcond := times_cond (μ' i) MeasurableSet.univ (S i)
    have heq : (μ i) univ = (μ' i) univ := by
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      simpa [measureReal_def] using (hmass i hi).symm
    simpa [A, B, hi, draw, heq] using hcond
  · have hμ : μ' i = μ i := hsame i hi
    simp [A, B, hi, hμ]

lemma draw_box_two (μ μ' : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (μ' i)]
    (D : Finset ι) (Q : ι → Set ℝ)
    (hmass : ∀ i ∈ D, (μ' i).real univ = (μ i).real univ)
    (mass : ∀ i ∈ D, (μ i).real univ ≤ 40 * (μ' i).real (Q i))
    (pos : ∀ i ∈ D, 0 < (μ i).real univ) :
    1 ≤ 40 ^ D.card *
      (Measure.pi (draw μ')).real (univ.pi (fun i => if i ∈ D then Q i else univ)) := by
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, ← Finset.prod_const]
  rw [← Finset.prod_subset (s₁ := D) (Finset.subset_univ D)
    (f := fun i => (draw μ' i (if i ∈ D then Q i else univ)).toReal)
    (fun i _ hi => by simp [hi])]
  rw [← Finset.prod_mul_distrib]
  apply Finset.one_le_prod₀
  intro i hi
  rw [ite_eq_left hi]
  apply le_of_mul_le_mul_left _ (pos i hi)
  have eq := congrArg ENNReal.toReal (times_cond (μ' i) MeasurableSet.univ (Q i))
  rw [ENNReal.toReal_mul, univ_inter] at eq
  have hμ : (μ' i).real univ = (μ i).real univ := hmass i hi
  have hdraw : (μ i).real univ * (draw μ' i (Q i)).toReal = (μ' i).real (Q i) := by
    have := eq
    rw [measureReal_def, measureReal_def] at hμ
    simpa [measureReal_def, draw, hμ] using this
  have hgoal : (μ i).real univ ≤
      40 * ((μ i).real univ * (draw μ' i (Q i)).toReal) := by
    rw [hdraw]
    exact mass i hi
  simpa [mul_one, mul_left_comm, measureReal_def] using hgoal

theorem resample_two_measure (μ μ' : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (μ' i)]
    (D : Finset ι) (Q : ι → Set ℝ)
    (hsame : ∀ i, i ∉ D → μ' i = μ i)
    (hmass : ∀ i ∈ D, (μ' i).real univ = (μ i).real univ)
    (mass : ∀ i ∈ D, (μ i).real univ ≤ 40 * (μ' i).real (Q i))
    (pos : ∀ i ∈ D, 0 < (μ i).real univ)
    {S T : Set (ι → ℝ)} (m : MeasurableSet T)
    (ok : ∀ x ∈ S, ∀ y, (∀ i ∈ D, y i ∈ Q i) → mix D (x, y) ∈ T) :
    (Measure.pi μ).real S ≤ 40 ^ D.card * (Measure.pi μ').real T := by
  let box := univ.pi (fun i => if i ∈ D then Q i else univ)
  have sub : S ×ˢ box ⊆ mix D ⁻¹' T := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply ok x hx y
    intro i hi
    simpa [hi] using hy i (mem_univ _)
  have h := measureReal_mono
    (μ := (Measure.pi μ).prod (Measure.pi (draw μ'))) sub
  rw [measureReal_prod_prod, measureReal_def
      (μ := (Measure.pi μ).prod (Measure.pi (draw μ'))),
    ← Measure.map_apply (mix_law_two μ μ' D hsame hmass).measurable m,
    (mix_law_two μ μ' D hsame hmass).map_eq] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 40 ^ D.card))
  rw [mul_left_comm]
  exact le_mul_of_one_le_right measureReal_nonneg
    (draw_box_two μ μ' D Q hmass mass pos)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}

/-- `lift_mass` with a replacement measure on the changed coordinates.
The existing `lift_mass` is the case `μ' = μ`. -/
lemma lift_mass_two_measure
    {κ : Sym2 V → ℝ → Fin m} {E : Sym2 V → Set ℝ}
    {μ μ' : Sym2 V → Measure ℝ}
    [∀ e, IsFiniteMeasure (μ e)] [∀ e, IsFiniteMeasure (μ' e)]
    {P : ConnStampedSubgraph G (Fin m) → Prop} {H : G.Subgraph}
    (D : Finset (Sym2 V)) (sub : (↑D : Set (Sym2 V)) ⊆ H.edgeSet)
    (Q : Sym2 V → Set ℝ)
    (hsame : ∀ e, e ∉ D → μ' e = μ e)
    (hmass : ∀ e ∈ D, (μ' e).real univ = (μ e).real univ)
    (pos : ∀ e ∈ G.edgeSet, 0 < (μ e).real univ)
    (mass : ∀ e ∈ D, (μ e).real univ ≤ 40 * (μ' e).real (Q e))
    {T : Set (Sym2 V → ℝ)}
    (lift : ∀ X ∈ stampFibre P H, ∀ x ∈ box κ E X, ∀ y,
      (∀ i ∈ D, y i ∈ Q i) → mix D (x, y) ∈ T) :
    (timeProduct μ H).real (retained P κ E H) ≤
      40 ^ H.edgeSet.ncard * (timeProduct μ' H).real T := by
  have mμ (e) (he : e ∈ D) : along H μ e = μ e := by simp [along, sub he]
  have mμ' (e) (he : e ∈ D) : along H μ' e = μ' e := by simp [along, sub he]
  have hsame' : ∀ e, e ∉ D → along H μ' e = along H μ e := by
    intro e he
    by_cases hh : e ∈ H.edgeSet
    · simp [along, hh, hsame e he]
    · simp [along, hh]
  have card : D.card ≤ H.edgeSet.ncard := by
    simpa using Set.ncard_le_ncard sub
  have hmass' : ∀ e ∈ D, (along H μ' e).real univ = (along H μ e).real univ := by
    intro e he
    rw [mμ' e he, mμ e he]
    exact hmass e he
  have u := resample_two_measure (along H μ) (along H μ') D Q hsame' hmass'
    (fun i hi => by rw [mμ _ hi, mμ' _ hi]; exact mass i hi)
    (fun i hi => by rw [mμ _ hi]; exact pos _ (H.edgeSet_subset (sub hi)))
    (S := retained P κ E H)
    (measurableSet_toMeasurable (timeProduct μ' H) T)
    (fun x hx y hy => by
      obtain ⟨X, hX, hx⟩ := mem_iUnion₂.mp hx
      exact subset_toMeasurable _ _ (lift X hX x hx y hy))
  change _ ≤ _ * (timeProduct μ' H).real _ at u
  rw [measureReal_def (μ := timeProduct μ' H) (s := toMeasurable _ _),
    measure_toMeasurable] at u
  exact u.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) card)
    ENNReal.toReal_nonneg)

end
end CoulombR3.Section3.Pins

namespace NewtonI.Physical
noncomputable section

open Trial CoulombR3.Section1

/-- A shift of size `2 N^{d₂-2ν}` is eventually shorter than one time block. -/
lemma eventually_shift_lt_block (bg : Background) :
    ∀ᶠ n : ℕ in atTop,
      2 * (n : ℝ) ^ (d2 bg - 2 * nu bg) <
        blockLen bg.T (n : ℝ) := by
  have hgap : 0 < 2 * nu bg - d2 bg := by
    have := d2_lt_two_nu bg
    linarith
  have hT := bg.hT
  have hsmall := (isLittleO_log_rpow_atTop hgap).bound
    (show 0 < bg.T / 8 by positivity)
  filter_upwards [eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually hsmall] with n hn hlog
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log n := log_pos_of_three_le hN3
  have hceil : (blockCount (n : ℝ) : ℝ) ≤ 2 * Real.log n := by
    have hle : (blockCount (n : ℝ) : ℝ) ≤ Real.log n + 1 :=
      (Nat.ceil_lt_add_one hlogpos.le).le
    have : (1 : ℝ) ≤ Real.log n := (one_lt_log_of_three_le hN3).le
    linarith
  have hlogle : Real.log n ≤ (bg.T / 8) * (n : ℝ) ^ (2 * nu bg - d2 bg) := by
    simpa [Real.norm_eq_abs, abs_of_pos hlogpos,
      abs_of_pos (Real.rpow_pos_of_pos hN _)] using hlog
  have hblock : bg.T / (2 * Real.log n) ≤ blockLen bg.T (n : ℝ) := by
    unfold blockLen
    exact div_le_div_of_nonneg_left hT.le (blockCount_pos hN3) hceil
  have hpowpos : 0 < (n : ℝ) ^ (2 * nu bg - d2 bg) := Real.rpow_pos_of_pos hN _
  have hinv : (n : ℝ) ^ (d2 bg - 2 * nu bg) =
      ((n : ℝ) ^ (2 * nu bg - d2 bg))⁻¹ := by
    rw [show d2 bg - 2 * nu bg = -(2 * nu bg - d2 bg) by ring, Real.rpow_neg hN.le]
  have hcmp : 2 * (n : ℝ) ^ (d2 bg - 2 * nu bg) ≤ bg.T / (4 * Real.log n) := by
    rw [hinv, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlogle
      (show 0 ≤ 8 * ((n : ℝ) ^ (2 * nu bg - d2 bg))⁻¹ by positivity)
    have heq : 8 * ((n : ℝ) ^ (2 * nu bg - d2 bg))⁻¹ *
        ((bg.T / 8) * (n : ℝ) ^ (2 * nu bg - d2 bg)) = bg.T := by
      field_simp [hpowpos.ne']
    have : 2 * ((n : ℝ) ^ (2 * nu bg - d2 bg))⁻¹ * (4 * Real.log n) ≤ bg.T := by
      convert hmul.trans_eq heq using 1
      ring
    convert this using 1
  have hstrict : bg.T / (4 * Real.log n) < bg.T / (2 * Real.log n) := by
    apply div_lt_div_of_pos_left hT (by positivity)
    nlinarith [hlogpos]
  exact (hcmp.trans_lt hstrict).trans_le hblock

end
end NewtonI.Physical
