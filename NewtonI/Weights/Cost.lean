import NewtonI.Weights.Ordered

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

abbrev I := ∫ t in (0:ℝ)..P.s, P.i t
lemma I_eq : P.I = ∫ t in P.J, P.i t := by
  rw [I,intervalIntegral.integral_of_le P.origin,integral_Icc_eq_integral_Ioc]
lemma I_nn : 0 ≤ P.I := intervalIntegral.integral_nonneg P.origin fun _ _ => P.i_nn _

lemma i_sub {B : Set ℝ} (hs : B ⊆ P.J) : (∫ t in B, P.i t) ≤ P.I := by
  rw [P.I_eq]
  exact setIntegral_mono_set P.ci.integrableOn_Icc (Eventually.of_forall P.i_nn)
    (Eventually.of_forall fun _ ht => hs ht)

lemma volume_bound {B : Set ℝ} {L : ℝ} (hs : B ⊆ P.J) (hl : 0 ≤ L)
    (h : ∀ t ∈ B, P.N*P.r t^2 ≤ L) :
    volume B ≤ ENNReal.ofReal (L*P.I) := by
  let E := P.J ∩ {t | P.N*P.clipped t^2 ≤ L}
  have hm : MeasurableSet E := measurableSet_Icc.inter
    (measurableSet_le (measurable_const.mul (P.clip_cont.measurable.pow_const 2)) measurable_const)
  have he : E ⊆ P.J := inter_subset_left
  have hb : B ⊆ E := fun x hx => ⟨hs hx,by
    change P.N*P.clipped x^2 ≤ L
    rw [P.clipped_eq hs hx]; exact h _ hx⟩
  have hf : volume E ≠ ⊤ := (measure_mono he |>.trans_lt measure_Icc_lt_top).ne
  have hi : (∫ _ in E, (1:ℝ)) ≤ ∫ t in E, L*P.i t := by
    apply setIntegral_mono_on (integrableOn_const hf) ((P.interval he P.ci).const_mul _) hm
    intro x hx
    have ha : P.N*P.clipped x^2 ≤ L := hx.2
    rw [P.clipped_eq he hx] at ha
    have hp := P.nn
    have hr := P.rad _ (he hx)
    rw [i,m,← mul_inv,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact ha
  rw [setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at hi
  apply (measure_mono hb).trans
  rw [← ofReal_measureReal hf]
  exact ENNReal.ofReal_le_ofReal (hi.trans (mul_le_mul_of_nonneg_left (P.i_sub he) hl))

lemma short_volume {B : Set ℝ} {U b : ℝ} (hs : B ⊆ P.J) (hu : 0 < U) (hb : 0 ≤ b)
    (h : ∀ t ∈ B, P.r t ≤ b) (small : ∀ t ∈ B, P.N*U^2*P.r t ≤ 36)
    (hi : P.I ≤ U) : volume B ≤ ENNReal.ofReal (36*b/U) := by
  have hL : 0 ≤ 36*b/U^2 := by positivity
  apply (P.volume_bound hs hL ?_).trans
  · apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_left hi hL).trans_eq
    field_simp
  · intro x hx
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (small x hx) (P.rad x (hs hx)).le,h x hx]

lemma shell_volume {B : Set ℝ} {U b : ℝ} (hs : B ⊆ P.J) (hu : 0 < U) (hb : 0 ≤ b)
    (h : ∀ t ∈ B, P.r t ≤ b) (hbu : b ≤ U) (hi : P.N*U^2*P.I ≤ 1) :
    volume B ≤ ENNReal.ofReal (b/U) := by
  have hn := P.nn
  apply (P.volume_bound hs (show 0 ≤ P.N*b^2 by positivity)
    (fun _ hx => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (P.rad _ (hs hx)).le (h _ hx) _) hn.le)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hu]
  linarith only [mul_le_mul_of_nonneg_left hbu
    (show 0 ≤ P.N*b*U*P.I from by have := P.I_nn; positivity),mul_le_mul_of_nonneg_left hi hb]

end Pulse

end
end NewtonI.Weights
