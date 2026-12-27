import NewtonI.Weights.Pulse

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

open Pair
namespace Pulse
variable (P : Pulse) {t : ℝ}

lemma interval {E : Set ℝ} (h : E ⊆ P.J) {f : ℝ → ℝ} (hc : ContinuousOn f P.J) :
    IntegrableOn f E := hc.integrableOn_Icc.mono_set h

lemma raw_block (l : ℕ) :
    P.raw.block P.T P.N l = P.Z⁻¹ *
      ((if l = 1 then P.start else 0) +
        P.ℓ⁻¹ * (∫ t in blockTrunc P.T P.N P.s l, P.i t) +
          ∫ t in blockTrunc P.T P.N P.s l, P.W t) := by
  have h : blockTrunc P.T P.N P.s l ⊆ P.J := inter_subset_right
  change (if l = 1 then P.start/P.Z else 0) +
    (∫ t in blockTrunc P.T P.N P.s l, P.rate t / P.Z) = _
  unfold rate
  rw [integral_div,integral_add ((P.interval h P.ci).const_mul _) (P.interval h P.cW),
    integral_const_mul]
  split_ifs <;> ring

lemma raw_pos :
    P.raw.pos = (P.ℓ⁻¹*(∫ t in (0:ℝ)..P.s, P.i t) +
      (∫ t in (0:ℝ)..P.s, P.W t))/P.Z := by
  change (∫ t in (0:ℝ)..P.s, P.rate t/P.Z) = _
  unfold rate
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    ((P.ci.intervalIntegrable_of_Icc P.origin).const_mul _)
    (P.cW.intervalIntegrable_of_Icc P.origin),intervalIntegral.integral_const_mul]

lemma raw_mass : P.raw.mass = (P.start + P.ℓ⁻¹*(∫ t in (0:ℝ)..P.s, P.i t) +
      (∫ t in (0:ℝ)..P.s, P.W t))/P.Z := by
  rw [P.raw.total P.origin P.dd,P.raw_pos,add_div,add_div]
  change P.start/P.Z + _ = _
  ring

lemma sum_raw : (∑ l ∈ Finset.Icc 1 (blockCount P.N), P.raw.block P.T P.N l) = P.raw.mass :=
  P.raw.total_blocks P.origin P.dd P.time P.sample P.duration

lemma D_mass : P.dStar.mass = P.m/(P.r 0^2*P.Q) + (∫ t in (0:ℝ)..P.s, P.D t) := by
  rw [P.dStar.total P.origin P.dd,P.initial_D]; rfl

theorem dStar_bound {E : Set ℝ} (hE : MeasurableSet E) {U : ℝ} (hu : 0 ≤ U)
    (h : ∀ t ∈ E ∩ Icc (-P.d) P.s, P.qHat t ≤ U) :
    P.dStar.μ.real E ≤ P.Z*U * P.raw.μ.real E := by
  have hi : P.dStar.init/P.d*volume.real (E ∩ Icc (-P.d) 0) ≤
      P.Z*U*(P.raw.init/P.d*volume.real (E ∩ Icc (-P.d) 0)) := by
    rcases (E ∩ Icc (-P.d) 0).eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    have he := h x ⟨hx.1,hx.2.1,hx.2.2.trans P.origin⟩
    rw [qHat,max_eq_right hx.2.2] at he
    rw [← mul_assoc,← mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    apply div_le_div_of_nonneg_right _ P.dd.le
    change P.start*P.Q ≤ P.Z*U*(P.start/P.Z)
    exact (mul_le_mul_of_nonneg_left he P.initial.le).trans_eq (by rw [mul_comm P.Z, mul_assoc,mul_div_cancel₀ _ P.ZZ.ne']; ring)
  have hs : E ∩ Ioc 0 P.s ⊆ P.J :=
    (inter_subset_right : E ∩ Ioc 0 P.s ⊆ _).trans Ioc_subset_Icc_self
  rw [P.dStar.apply hE P.dd,P.raw.apply hE P.dd,mul_add,← integral_const_mul]
  apply add_le_add hi
  apply setIntegral_mono_on (P.interval hs P.cD)
    ((P.interval hs P.raw.cont).const_mul _) (hE.inter measurableSet_Ioc)
  intro x hx
  have he := h x ⟨hx.1,(neg_nonpos.mpr P.dd.le).trans hx.2.1.le,hx.2.2⟩
  rw [qHat,max_eq_left hx.2.1.le] at he
  exact (P.qD (hs hx)).trans ((mul_le_mul he (P.W_rate (hs hx)) (P.W_nn (hs hx)) hu).trans_eq
    (show U*P.rate x = P.Z*U*(P.rate x/P.Z) by rw [mul_comm P.Z, mul_assoc,mul_div_cancel₀ _ P.ZZ.ne']))

end Pulse

end
end NewtonI.Weights
