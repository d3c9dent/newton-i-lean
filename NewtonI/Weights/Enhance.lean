import NewtonI.Weights.Blocks

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

/-! The two modifications of (enhance) are separated. Λ multiplies
also the initial mass. The incident profile term is positive-time only. -/

structure Extra (P : Pulse) where
  Λ : ℝ
  B : ℝ → ℝ
  R : ℝ
  one : 1 ≤ Λ
  c : ContinuousOn B P.J
  nn : ∀ t ∈ P.J, 0 ≤ B t
  bound : ∀ t ∈ P.J, Λ + B t ≤ R

namespace Extra
variable {P : Pulse} (E : Extra P) {t : ℝ}

lemma pos : 0 < E.Λ := zero_lt_one.trans_le E.one
lemma Λ_upper : E.Λ ≤ E.R := (le_add_of_nonneg_right (E.nn 0 P.zero)).trans (E.bound 0 P.zero)
lemma R_one : 1 ≤ E.R := E.one.trans E.Λ_upper
lemma R_pos : 0 < E.R := E.pos.trans_le E.Λ_upper

def ω : Density P.s P.d where
  init := E.Λ * P.raw.init
  f t := E.Λ * P.raw.f t + E.B t * P.D t / P.Z
  nn := mul_nonneg E.pos.le P.raw.nn
  cont := (continuousOn_const.mul P.raw.cont).add ((E.c.mul P.cD).div_const _)
  nonneg t h := add_nonneg (mul_nonneg E.pos.le (P.raw.nonneg t h))
    (div_nonneg (mul_nonneg (E.nn t h) (P.D_nn h)) P.ZZ.le)

abbrev w := E.ω.mass
abbrev stamp (l : ℕ) := E.ω.block P.T P.N l

lemma sum_stamp : (∑ l ∈ Finset.Icc 1 (blockCount P.N), E.stamp l) = E.w :=
  E.ω.total_blocks P.origin P.dd P.time P.sample P.duration

lemma eq_stamp (l : ℕ) :
    E.stamp l = E.Λ * P.raw.block P.T P.N l +
      (∫ t in blockTrunc P.T P.N P.s l, E.B t * P.D t) / P.Z := by
  have h : blockTrunc P.T P.N P.s l ⊆ P.J := inter_subset_right
  change (if l = 1 then E.Λ*P.raw.init else 0) + (∫ t in blockTrunc P.T P.N P.s l,
    E.Λ * P.raw.f t + E.B t * P.D t / P.Z) = _
  rw [integral_add (g:=fun t => E.B t * P.D t / P.Z) ((P.interval h P.raw.cont).const_mul _)
    (P.interval h ((E.c.mul P.cD).div_const _)),integral_const_mul,integral_div,Density.block]
  split_ifs <;> ring

lemma lower (ht : t ∈ P.J) : E.Λ * P.raw.f t ≤ E.ω.f t :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg (E.nn _ ht) (P.D_nn ht)) P.ZZ.le)

lemma upper (ht : t ∈ P.J) : E.ω.f t ≤ E.R * P.raw.f t := by
  have h : E.B t * P.D t / P.Z ≤ E.B t * P.raw.f t := by
    change _ ≤ E.B t * (P.rate t/P.Z)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      ((P.D_W ht).trans (P.W_rate ht)) P.ZZ.le) (E.nn _ ht)
  exact (add_le_add (le_refl (E.Λ * P.raw.f t)) h).trans
    ((add_mul E.Λ (E.B t) _).symm.le.trans
      (mul_le_mul_of_nonneg_right (E.bound _ ht) (P.raw.nonneg _ ht)))

lemma base_le : P.raw.μ ≤ E.ω.μ := by
  have h := P.raw.compare E.ω P.dd zero_le_one
    (by rw [one_mul]; exact le_mul_of_one_le_left P.raw.nn E.one)
    fun _ ht => by
      rw [one_mul]
      exact (le_mul_of_one_le_left (P.raw.nonneg _ ht) E.one).trans (E.lower ht)
  simpa using h

lemma le_base : E.ω.μ ≤ ENNReal.ofReal E.R • P.raw.μ :=
  E.ω.compare P.raw P.dd E.R_pos.le
    (mul_le_mul_of_nonneg_right E.Λ_upper P.raw.nn) fun _ ht => E.upper ht

lemma apply_lower {A : Set ℝ} : P.raw.μ.real A ≤ E.ω.μ.real A := by
  let := E.ω.finite
  exact ENNReal.toReal_mono (measure_ne_top _ _) (E.base_le A)

lemma apply_upper {A : Set ℝ} (ha : MeasurableSet A) :
    E.ω.μ.real A ≤ E.R * P.raw.μ.real A :=
  E.ω.between P.raw ha P.dd (mul_le_mul_of_nonneg_right E.Λ_upper P.raw.nn)
    (fun _ ht => E.upper (Ioc_subset_Icc_self ht.2))

lemma mass_bounds : P.raw.mass ≤ E.w ∧ E.w ≤ E.R*P.raw.mass :=
  ⟨E.apply_lower,E.apply_upper MeasurableSet.univ⟩

lemma start_le : P.start/P.Z ≤ E.w :=
  (P.raw.init_le P.origin P.dd).trans E.mass_bounds.1

lemma w_pos : 0 < E.w := (div_pos P.initial P.ZZ).trans_le E.start_le

lemma W_le : (∫ t in (0:ℝ)..P.s, P.W t) ≤ P.Z * E.w := by
  have h := (P.raw.pos_le P.origin P.dd).trans E.mass_bounds.1
  rw [P.raw_pos,div_le_iff₀ P.ZZ,mul_comm _ P.Z] at h
  exact (le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr P.length).le
    (intervalIntegral.integral_nonneg P.origin (fun t _ => P.i_nn t)))).trans h

lemma dStar_bound {A : Set ℝ} (ha : MeasurableSet A) {U : ℝ} (hu : 0 ≤ U)
    (h : ∀ t ∈ A ∩ Icc (-P.d) P.s, P.qHat t ≤ U) :
    P.dStar.μ.real A ≤ P.Z * U * E.ω.μ.real A :=
  (P.dStar_bound ha hu h).trans (mul_le_mul_of_nonneg_left E.apply_lower (mul_nonneg P.ZZ.le hu))

end Extra

end
end NewtonI.Weights
