import NewtonI.Weights.Shell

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

def distBound (U C : ℝ) (B : Set ℝ) :=
  ∀ b, 0 < b → volume (B ∩ {t | P.r t ≤ b}) ≤ ENNReal.ofReal (C*b/U)

def clipped (t : ℝ) := P.r (P.clip t)
lemma clip_cont : Continuous P.clipped :=
  P.cr.comp_continuous (show Continuous P.clip by unfold clip; fun_prop) P.clip_mem

variable {U C d : ℝ} {B : Set ℝ}

lemma restrict_dist (h : P.distBound U C B) {E : Set ℝ} (he : E ⊆ B) :
    P.distBound U C E :=
  fun b hb => (measure_mono (inter_subset_inter he (Subset.refl _))).trans (h _ hb)

lemma clipped_eq (h : B ⊆ P.J) :
    EqOn P.clipped P.r B := fun _ ht => by rw [clipped,P.clip_eq (h ht)]

lemma dist_clip (h : P.distBound U C B) (hs : B ⊆ P.J) (b : ℝ) (hb : 0 < b) :
    volume (B ∩ {t | P.clipped t ≤ b}) ≤ ENNReal.ofReal (C*b/U) :=
  (measure_mono (show B ∩ {t | P.clipped t ≤ b} ⊆ B ∩ {t | P.r t ≤ b} from
    fun x hx => ⟨hx.1,(P.clipped_eq hs hx.1).symm.le.trans hx.2⟩)).trans
      (h b hb)

lemma power_eq (h : MeasurableSet B) (hs : B ⊆ P.J) (ν : ℕ) :
    (∫⁻ t in B, ENNReal.ofReal ((P.clipped t ^ ν)⁻¹)) =
      ENNReal.ofReal (∫ t in B, (P.r t ^ ν)⁻¹) := by
  have hc : ContinuousOn (fun t => (P.r t^ν)⁻¹) P.J :=
    (P.cr.pow _).inv₀ (fun x hx => (pow_pos (P.rad x hx) _).ne')
  have hnn : 0 ≤ᵐ[volume.restrict B] (fun t => (P.r t ^ ν)⁻¹) :=
    (ae_restrict_mem h).mono fun x hx => (inv_pos.mpr (pow_pos (P.rad _ (hs hx)) _)).le
  rw [ofReal_integral_eq_lintegral_ofReal (P.interval hs hc) hnn]
  exact setLIntegral_congr_fun h (fun t ht => by simp only [P.clipped_eq hs ht])

theorem ordered {ν : ℕ} (hν : 2 ≤ ν) (h : MeasurableSet B) (hs : B ⊆ P.J)
    (hc : 0 ≤ C) (hu : 0 < U) (hd : 0 < d)
    (hl : ∀ t ∈ B, d ≤ P.r t) (hb : P.distBound U C B) :
    (∫ t in B, (P.r t ^ ν)⁻¹) ≤ 4*C*(d^(ν-1))⁻¹/U := by
  have he := ordered_impulse_lintegral_pow h P.clip_cont.measurable
    (fun t ht => (P.rad _ (hs ht)).trans_eq (P.clipped_eq hs ht).symm)
    hc hu (P.dist_clip hb hs) hd hν
  have sub : B ⊆ {t | d ≤ P.clipped t} := fun t ht => (hl _ ht).trans_eq (P.clipped_eq hs ht).symm
  rw [inter_eq_self_of_subset_left sub,P.power_eq h hs] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

theorem ordered_sq (h : MeasurableSet B) (hs : B ⊆ P.J)
    (hc : 0 ≤ C) (hu : 0 < U) (hb : P.distBound U C B) :
    (∫ t in B, (P.r t ^ 2)⁻¹)^2 ≤ 8*C/U*(∫ t in B, (P.r t^3)⁻¹) := by
  have he := ordered_impulse_lintegral_sq h P.clip_cont.measurable
    (fun t ht => (P.rad _ (hs ht)).trans_eq (P.clipped_eq hs ht).symm)
    hc hu (P.dist_clip hb hs)
  have hi (ν : ℕ) : 0 ≤ ∫ t in B, (P.r t^ν)⁻¹ :=
    setIntegral_nonneg h fun _ hx => (inv_pos.mpr (pow_pos (P.rad _ (hs hx)) _)).le
  rw [P.power_eq h hs,P.power_eq h hs,← ENNReal.ofReal_pow (hi _),
    ← ENNReal.ofReal_mul (by positivity)] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (hi _))).mp he

end Pulse

end
end NewtonI.Weights
