import CoulombR3.Section2.RoughIntegralFlow
import CoulombR3.Section2.Kernels
open MeasureTheory Set Filter Function
open scoped Interval
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
variable (B : VlasovBackground)
def rhs (t : ℝ) (z : PhasePoint) : PhasePoint :=
  (z.2, if t < 0 then 0 else B.E t z.1)

theorem lip (t : ℝ) (x y : PhasePoint) :
    ‖rhs B t x - rhs B t y‖ ≤ max 1 B.L0 * ‖x-y‖ := by
  apply max_le
  · exact (show ‖x.2-y.2‖ ≤ ‖x-y‖ from le_max_right ..).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
  · by_cases ht : t < 0
    · simp [rhs,ht]
    · simpa only [rhs,if_neg ht,Prod.snd_sub] using
        (B.hE_lip_global t x.1 y.1).trans
          (mul_le_mul (le_max_right (1:ℝ) B.L0) (show ‖x.1-y.1‖ ≤ ‖x-y‖ from le_max_left ..)
            (norm_nonneg _) (zero_le_one.trans (le_max_left ..)))

theorem integrable {a : ℝ} (ha : 0 ≤ a) (x : ℝ → PhasePoint)
    (hx : ContinuousOn x (Icc (-a) B.T)) :
    IntegrableOn (fun t => rhs B t (x t)) (Icc (-a) B.T) := by
  refine (hx.snd.integrableOn_Icc).prodMk ?_
  change IntegrableOn (fun t => if t < 0 then (0:R3) else B.E t (x t).1) _ _
  have he : Icc (-a) B.T = Ico (-a) 0 ∪ Icc 0 B.T := by
    ext t
    simp only [mem_Icc,mem_union,mem_Ico]
    grind [B.hT]
  rw [he]
  apply IntegrableOn.union
  · refine (integrableOn_zero (s := Ico (-a) 0) (μ := volume)).congr_fun ?_ measurableSet_Ico
    intro t ht
    simp [ht.2]
  · have hc : ContinuousOn (fun t => B.E t (x t).1) (Icc 0 B.T) :=
      B.hE_cont.comp (continuousOn_id.prodMk (hx.fst.mono (Icc_subset_Icc_left (neg_nonpos.mpr ha))))
        (fun _ ht => ⟨ht,trivial⟩)
    refine hc.integrableOn_Icc.congr_fun ?_ measurableSet_Icc
    intro t ht
    simp [not_lt.mpr ht.1]

variable {a : ℝ} (ha : 0 ≤ a)
def flow {t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (-a) B.T) :
    RoughIntegralFlow (-a) B.T t (rhs B) :=
  RoughIntegralFlow.construct ht (zero_le_one.trans (le_max_left ..)) _ (integrable B ha)
    (fun t _ => lip B t)

def psi (ha : 0 ≤ a) (t u : ℝ) (z : PhasePoint) : PhasePoint :=
  if ht : t ∈ Icc (-a) B.T then
    if u ∈ Icc (-a) B.T then (flow B ha ht).atPhase z u else z
  else z

theorem psi_eq {t u : ℝ} (ht : t ∈ Icc (-a) B.T) (hu : u ∈ Icc (-a) B.T) (z : PhasePoint) :
    psi B ha t u z = (flow B ha ht).atPhase z u := by simp [psi,ht,hu]

theorem psi_meas (t u : ℝ) : Measurable (psi B ha t u) := by
  by_cases ht : t ∈ Icc (-a) B.T
  · by_cases hu : u ∈ Icc (-a) B.T
    · have hl : LipschitzWith ⟨Real.exp (max 1 B.L0 * |u-t|),Real.exp_nonneg _⟩ (psi B ha t u) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [psi_eq B ha ht hu,psi_eq B ha ht hu,dist_eq_norm,dist_eq_norm,mul_comm]
        exact (flow B ha ht).phase_lipschitz ht (zero_le_one.trans (le_max_left ..))
          (integrable B ha) (fun t _ => lip B t) x y u hu
      exact hl.continuous.measurable
    · rw [show psi B ha t u = id by ext z <;> simp [psi,ht,hu] ]; exact measurable_id
  · rw [show psi B ha t u = id by ext z <;> simp [psi,ht] ]; exact measurable_id

theorem ode {t u : ℝ} (ht : t ∈ Icc (-a) B.T) (hu : u ∈ Icc (-a) B.T) (z : PhasePoint) :
    (psi B ha t u z).1 - z.1 = (∫ r in t..u, (psi B ha t r z).2) ∧
    (psi B ha t u z).2 - z.2 =
      ∫ r in t..u, if r < 0 then (0:R3) else B.E r (psi B ha t r z).1 := by
  let U := flow B ha ht
  have hsub := uIcc_subset_Icc ht hu
  have hi := ((integrable B ha _ (U.continuousOn z)).mono_set hsub).intervalIntegrable
  have eq := U.equation z u hu
  rw [psi_eq B ha ht hu]
  change U.atPhase z u = _ at eq
  have he : U.atPhase z u - z = ∫ r in t..u, rhs B r (U.atPhase z r) := by
    rw [eq,add_sub_cancel_left]
  constructor
  · have h := congrArg (ContinuousLinearMap.fst ℝ R3 R3) he
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi] at h
    refine h.trans (intervalIntegral.integral_congr ?_)
    intro r hr
    dsimp only
    rw [psi_eq B ha ht (hsub hr)]
    rfl
  · have h := congrArg (ContinuousLinearMap.snd ℝ R3 R3) he
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi] at h
    refine h.trans (intervalIntegral.integral_congr ?_)
    intro r hr
    dsimp only
    rw [psi_eq B ha ht (hsub hr)]
    rfl
end
end CoulombR3.Section2.Background
