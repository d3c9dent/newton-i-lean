import NewtonI.VP.Kernel
import NewtonI.VP.TowerMixed

/-! Newton-I, l:window. Explicit force and operator norm estimates on a
single classical time slice. The far part is estimated against mass one. -/
open MeasureTheory Metric Set Filter Function
open CoulombR3.Section1 CoulombR3.Section2.Background
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 900000

def ballVol (R : ℝ) : ℝ := 4 / 3 * Real.pi * R ^ 3

theorem density_mass {f : PhasePoint → ℝ} (hf : Continuous f)
    (hn : ∀ z, 0 ≤ f z) (hp : IsProbabilityMeasure (phaseDensity f)) :
    (∫ z, f z) = 1 := by
  have h := hp.measure_univ
  rw [phaseDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hf.aestronglyMeasurable,h,
    ENNReal.toReal_one]

namespace ClassicalDensity
variable {T t : ℝ} (P : ClassicalDensity T)

theorem integrable_slice (ht : t ∈ Icc 0 T) : Integrable (P.f t) := by
  apply (P.jet.slice ht).integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:PhasePoint) P.c₀)
    (fun z hz => mem_closedBall_zero_iff.mpr (P.jet.supp t ht z hz))

def regTerm (t : ℝ) (x : R3) (z : PhasePoint) := P.f t z • outer (x-z.1)
def singTerm (t : ℝ) (x : R3) (z : PhasePoint) := P.f t (flipAt x z) • residual z.1

theorem reg_dom (ht : t ∈ Icc 0 T) (x : R3) (z : PhasePoint) :
    ‖P.regTerm t x z‖ ≤ P.f t z := by
  rw [regTerm,norm_smul,Real.norm_of_nonneg (P.nonneg t ht z)]
  exact mul_le_of_le_one_right (P.nonneg t ht z) (outer_bound _)

theorem reg_int (ht : t ∈ Icc 0 T) (x : R3) : Integrable (P.regTerm t x) := by
  have hc := P.jet.slice ht
  have he : Continuous outer := by
    unfold outer coeff
    fun_prop (disch := intro x; positivity)
  exact (P.integrable_slice ht).mono'
    (hc.smul (he.comp (continuous_const.sub continuous_fst))).aestronglyMeasurable
    (Eventually.of_forall (P.reg_dom ht x))

theorem sing_int (ht : t ∈ Icc 0 T) (x : R3) : Integrable (P.singTerm t x) := by
  have hi := (P.poisson_int ht x).sub (P.reg_int ht x)
  refine ((flip_vol x).integrable_comp hi.1).mpr hi |>.congr (Eventually.of_forall ?_)
  intro z
  simp only [Function.comp_apply,Pi.sub_apply,regTerm,singTerm,residual,smul_sub]
  change P.f t (flipAt x z) • gravity (x - (x - z.1)) -
    P.f t (flipAt x z) • outer (x - (x - z.1)) = _
  rw [sub_sub_cancel]

theorem split (ht : t ∈ Icc 0 T) (x : R3) :
    selfField P.f t x = (∫ z, P.regTerm t x z) + ∫ z, P.singTerm t x z := by
  have he : P.singTerm t x =
      (fun z : PhasePoint => P.f t z • gravity (x-z.1) - P.regTerm t x z) ∘ flipAt x := by
    funext z
    simp only [Function.comp_apply,regTerm,singTerm,residual,smul_sub]
    change _ = P.f t (flipAt x z) • gravity (x - (x - z.1)) -
      P.f t (flipAt x z) • outer (x - (x - z.1))
    rw [sub_sub_cancel]
  rw [he,Function.comp_def,(flip_vol x).integral_comp (flipAt x).measurableEmbedding
    (fun z : PhasePoint => P.f t z • gravity (x-z.1) - P.regTerm t x z),
    integral_sub (P.poisson_int ht x) (P.reg_int ht x),selfField]
  abel

theorem force_bound {F R : ℝ} (ht : t ∈ Icc 0 T)
    (hm : (∫ z, P.f t z) = 1) (hF : 0 ≤ F) (hR : 0 ≤ R)
    (hf : ∀ z, P.f t z ≤ F) (hs : ∀ z, P.f t z ≠ 0 → ‖z.2‖ ≤ R) (x : R3) :
    ‖selfField P.f t x‖ ≤ 1 + 4 * Real.pi * ballVol R * F := by
  rw [P.split ht x]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (P.reg_int ht x).norm (P.integrable_slice ht) (P.reg_dom ht x)).trans hm.le)
  have h : ∀ z, ‖P.singTerm t x z‖ ≤ F * nearK R z := by
    intro z
    exact residual_major R z hF ((Real.norm_of_nonneg (P.nonneg t ht _)).le.trans
      (hf (flipAt x z))) (hs (flipAt x z))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (P.sing_int ht x).norm ((near_int R).const_mul F) h).trans_eq ?_)
  rw [integral_const_mul,integral_nearK hR,ballVol]
  ring

theorem force_lip {L R : ℝ} (ht : t ∈ Icc 0 T)
    (hm : (∫ z, P.f t z) = 1) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hf : ∀ z w, ‖P.f t z-P.f t w‖ ≤ L * ‖z-w‖)
    (hs : ∀ z, P.f t z ≠ 0 → ‖z.2‖ ≤ R) (x y : R3) :
    ‖selfField P.f t x - selfField P.f t y‖ ≤
      (2 + 4 * Real.pi * ballVol R * L) * ‖x-y‖ := by
  rw [P.split ht x,P.split ht y,add_sub_add_comm,
    ← integral_sub (P.reg_int ht x) (P.reg_int ht y),
    ← integral_sub (P.sing_int ht x) (P.sing_int ht y),add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · have h : ∀ z, ‖P.regTerm t x z - P.regTerm t y z‖ ≤ P.f t z * (2*‖x-y‖) := by
      intro z
      rw [regTerm,regTerm,← smul_sub,norm_smul,Real.norm_of_nonneg (P.nonneg t ht z)]
      exact mul_le_mul_of_nonneg_left (by simpa only [sub_sub_sub_cancel_right] using outer_lip (x-z.1) (y-z.1)) (P.nonneg t ht z)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      ((P.reg_int ht x).sub (P.reg_int ht y)).norm
      ((P.integrable_slice ht).mul_const (2*‖x-y‖)) h).trans_eq ?_)
    rw [integral_mul_const,hm,one_mul]
  · have h : ∀ z, ‖P.singTerm t x z - P.singTerm t y z‖ ≤ L*‖x-y‖ * nearK R z := by
      intro z
      rw [singTerm,singTerm,← sub_smul]
      apply residual_major R z (by positivity)
      · refine (hf _ _).trans_eq ?_
        change L * ‖((x-z.1,z.2) : PhasePoint) - (y-z.1,z.2)‖ = _
        simp [Prod.norm_def,sub_sub_sub_cancel_right]
      · intro hn
        by_cases hz : P.f t (flipAt x z) = 0
        · exact hs (flipAt y z) (fun e => hn (by rw [hz,e,sub_zero]))
        exact hs (flipAt x z) hz
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      ((P.sing_int ht x).sub (P.sing_int ht y)).norm
      ((near_int R).const_mul (L*‖x-y‖)) h).trans_eq ?_)
    rw [integral_const_mul,integral_nearK hR,ballVol]
    ring

theorem grad_bound {L R : ℝ} (ht : t ∈ Icc 0 T)
    (hm : (∫ z, P.f t z) = 1) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hf : ∀ z w, ‖P.f t z-P.f t w‖ ≤ L * ‖z-w‖)
    (hs : ∀ z, P.f t z ≠ 0 → ‖z.2‖ ≤ R) :
    P.D₀ t ≤ 2 + 4 * Real.pi * ballVol R * L := by
  have hc : 0 ≤ 2 + 4 * Real.pi * ballVol R * L := by unfold ballVol; positivity
  have h : LipschitzWith ⟨_,hc⟩ (selfField P.f t) :=
    LipschitzWith.of_dist_le_mul (by
      intro x y
      rw [dist_eq_norm,dist_eq_norm]
      exact P.force_lip ht hm hL hR hf hs x y)
  rw [P.d_eq t ht]
  exact ciSup_le (fun x => (P.de t ht x).le_of_lipschitz h)
end ClassicalDensity
end
end NewtonI.VP
