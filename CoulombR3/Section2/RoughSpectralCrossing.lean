import CoulombR3.Section2.RoughMain
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Order.Interval.Finset.Fin

/-! Spectral crossing estimate for the symmetric Riccati chart of a cut. -/

open Set MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace CoulombR3.Section2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

private theorem rough_eigen_coord_zero (b : OrthonormalBasis (Fin n) ℝ E)
    (S : Finset (Fin n)) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range fun j : S => b j))
    {i : Fin n} (hi : i ∉ S) : b.repr x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      have hne : (j : Fin n) ≠ i := fun h => hi (h ▸ j.property)
      rw [b.repr_self, PiLp.single_apply, if_neg hne.symm]
  | zero => simp
  | add x y hx hy hx' hy' => simp [map_add, hx', hy']
  | smul a x hx hx' => simp [map_smul, hx']

private theorem rough_rayleigh_sum {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n) (x : E) :
    ⟪x, A x⟫_ℝ = ∑ i, hA.eigenvalues hn i * ((hA.eigenvectorBasis hn).repr x i) ^ 2 := by
  rw [← (hA.eigenvectorBasis hn).repr.inner_map_map, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hA.eigenvectorBasis_apply_self_apply hn x i]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

omit [FiniteDimensional ℝ E] in
private theorem rough_rayleigh_norm (b : OrthonormalBasis (Fin n) ℝ E) (x : E) :
    ∑ i, (b.repr x i) ^ 2 = ‖x‖ ^ 2 := by
  rw [← b.repr.norm_map x, PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]

set_option maxHeartbeats 1200000 in
/-- Pointwise lower domination of the quadratic forms gives exactly
the corresponding lower shift of every ordered eigenvalue. -/
theorem rough_eigenvalues_shift {A B : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hn : Module.finrank ℝ E = n)
    {d : ℝ} (hdom : ∀ x, ⟪x, A x⟫_ℝ + d * ‖x‖ ^ 2 ≤ ⟪x, B x⟫_ℝ) (i : Fin n) :
    hA.eigenvalues hn i + d ≤ hB.eigenvalues hn i := by
  let lo := Finset.Iic i
  let hi := Finset.Ici i
  let U := Submodule.span ℝ (Set.range fun j : lo => hA.eigenvectorBasis hn j)
  let V := Submodule.span ℝ (Set.range fun j : hi => hB.eigenvectorBasis hn j)
  have hU : Module.finrank ℝ U = i.val + 1 := by
    change Module.finrank ℝ (Submodule.span ℝ
      (Set.range ((hA.eigenvectorBasis hn) ∘ (Subtype.val : lo → Fin n)))) = _
    rw [finrank_span_eq_card ((hA.eigenvectorBasis hn).orthonormal.linearIndependent.comp
      (fun j : lo => (j : Fin n)) Subtype.val_injective)]
    rw [Fintype.card_coe]; exact Fin.card_Iic _
  have hV : Module.finrank ℝ V = n - i.val := by
    change Module.finrank ℝ (Submodule.span ℝ
      (Set.range ((hB.eigenvectorBasis hn) ∘ (Subtype.val : hi → Fin n)))) = _
    rw [finrank_span_eq_card ((hB.eigenvectorBasis hn).orthonormal.linearIndependent.comp
      (fun j : hi => (j : Fin n)) Subtype.val_injective)]
    rw [Fintype.card_coe]; exact Fin.card_Ici _
  have hinter : U ⊓ V ≠ ⊥ := by
    intro hbot
    have hh := U.finrank_sup_add_finrank_inf_eq V
    rw [hbot, finrank_bot, add_zero, hU, hV] at hh
    have hc := Submodule.finrank_le (U ⊔ V)
    rw [hn] at hc
    omega
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ U ⊓ V, x ≠ (0 : E) := by
    by_contra! hh
    exact hinter ((Submodule.eq_bot_iff _).2 hh)
  have hlow : hA.eigenvalues hn i * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ := by
    rw [rough_rayleigh_sum hA hn, ← rough_rayleigh_norm (hA.eigenvectorBasis hn) x,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    by_cases hji : j ≤ i
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues_antitone hn hji) (sq_nonneg _)
    · have hz := rough_eigen_coord_zero _ lo hx.1 (i := j) (by simpa [lo] using hji)
      rw [hz, zero_pow (by norm_num : 2 ≠ 0), mul_zero, mul_zero]
  have hupp : ⟪x, B x⟫_ℝ ≤ hB.eigenvalues hn i * ‖x‖ ^ 2 := by
    rw [rough_rayleigh_sum hB hn, ← rough_rayleigh_norm (hB.eigenvectorBasis hn) x,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    by_cases hij : i ≤ j
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues_antitone hn hij) (sq_nonneg _)
    · have hz := rough_eigen_coord_zero _ hi hx.2 (i := j) (by simpa [hi] using hij)
      rw [hz, zero_pow (by norm_num : 2 ≠ 0), mul_zero, mul_zero]
  exact le_of_mul_le_mul_right
    (by linarith only [hlow, hupp, hdom x, show
      (hA.eigenvalues hn i + d) * ‖x‖ ^ 2 = hA.eigenvalues hn i * ‖x‖ ^ 2 + d * ‖x‖ ^ 2 by ring])
    (sq_pos_of_pos (norm_pos_iff.mpr hx0))

/-- If the linear map nearly kills a unit vector, some ordered eigenvalue
lies in the corresponding interval about zero. -/
theorem rough_eigenvalue_small {S : E →ₗ[ℝ] E}
    (hS : S.IsSymmetric) (hn : Module.finrank ℝ E = n)
    {δ : ℝ} (hδ : 0 ≤ δ) {x : E} (hx : x ≠ 0) (hsmall : ‖S x‖ ≤ δ * ‖x‖) :
    ∃ i, |hS.eigenvalues hn i| ≤ δ := by
  by_contra! h
  let b := hS.eigenvectorBasis hn
  have hε : ∃ i, b.repr x i ≠ 0 := by
    by_contra! hz
    have he : b.repr x = 0 := by ext i; exact hz i
    exact hx (b.repr.injective (he.trans b.repr.map_zero.symm))
  obtain ⟨j, hj⟩ := hε
  have hlt : δ ^ 2 * ‖x‖ ^ 2 < ‖S x‖ ^ 2 := by
    rw [← rough_rayleigh_norm b x, ← rough_rayleigh_norm b (S x), Finset.mul_sum]
    simp_rw [show ∀ i, b.repr (S x) i = hS.eigenvalues hn i * b.repr x i from
      hS.eigenvectorBasis_apply_self_apply hn x, mul_pow]
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_right
        (by simpa only [sq_abs] using (pow_le_pow_left₀ hδ (h i).le 2)) (sq_nonneg _)
    · refine ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_right ?_ (sq_pos_of_ne_zero hj)⟩
      simpa only [sq_abs] using (pow_lt_pow_left₀ (h j) hδ (by norm_num : 2 ≠ 0))
  have hh := pow_le_pow_left₀ (norm_nonneg _) hsmall 2
  rw [mul_pow] at hh
  exact (not_lt_of_ge hh) hlt

/-- A symmetric chart with a positive lower bound on the growth of its
quadratic form has only (O(\delta)) near-singular time. -/
theorem rough_symmetric_bad_time {a b c δ : ℝ}
    (S : ℝ → E →ₗ[ℝ] E) (hS : ∀ t, (S t).IsSymmetric)
    (hn : Module.finrank ℝ E = n) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hdom : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ ≤ t₂ →
      ∀ x, ⟪x, S t₁ x⟫_ℝ + (c * (t₂ - t₁)) * ‖x‖ ^ 2 ≤ ⟪x, S t₂ x⟫_ℝ) :
    volume {t ∈ Icc a b | ∃ x : E, x ≠ 0 ∧ ‖S t x‖ ≤ δ * ‖x‖} ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (2 * δ / c) := by
  let E' (i : Fin n) := {t ∈ Icc a b | |(hS t).eigenvalues hn i| ≤ δ}
  have hcover : {t ∈ Icc a b | ∃ x : E, x ≠ 0 ∧ ‖S t x‖ ≤ δ * ‖x‖} ⊆ ⋃ i, E' i := by
    rintro t ⟨ht, x, hx, hs⟩
    obtain ⟨i, hi⟩ := rough_eigenvalue_small (hS t) hn hδ hx hs
    exact mem_iUnion.mpr ⟨i, ht, hi⟩
  refine ((measure_mono hcover).trans (measure_iUnion_fintype_le volume E')).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (2 * δ / c) :=
      Finset.sum_le_sum fun i _ => monotone_crossing_measure_le hc hδ
        (fun t => (hS t).eigenvalues hn i)
        (fun t₁ ht₁ t₂ ht₂ ht => (le_sub_iff_add_le).2
          (by rw [add_comm]; exact rough_eigenvalues_shift (hS t₁) (hS t₂) hn (hdom t₁ ht₁ t₂ ht₂ ht) i))
    _ = _ := by simp [nsmul_eq_mul]

end CoulombR3.Section2
