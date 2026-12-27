import NewtonI.Linear.Second

/-! Recover a polynomial full phase bound from a polynomial position
response and a polynomial coefficient bound, without exponentiating
either bound. -/
open MeasureTheory Set Function
open scoped Topology
namespace NewtonI.Linear
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T s t P : ℝ}

lemma unit_segment (hT : T ≤ 1) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : |t-s| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨by linarith [ht.2,hs.1],by linarith [hs.2,ht.1]⟩

lemma integral_unit {g : ℝ → E} {M : ℝ} (hT : T ≤ 1)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hg : ∀ u ∈ Icc 0 T, ‖g u‖ ≤ M) :
    ‖∫ u in s..t, g u‖ ≤ M :=
  (intervalIntegral.norm_integral_le_of_norm_le_const (C:=M)
    (fun u hu => hg u (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hu)))).trans
    (mul_le_of_le_one_right ((norm_nonneg _).trans (hg s hs)) (unit_segment hT hs ht))

namespace System
variable [FiniteDimensional ℝ E] [CompleteSpace E] (S : System 0 T E)

lemma subtract_initial (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : E × E) :
    S.X s z t - z.1 = S.response t s z.2 + ∫ u in s..t, S.response t u (S.L u z.1) := by
  have hi := uIcc_subset_Icc hs ht
  have h := S.forced_pos (x:=fun u => S.X s z u - z.1) (v:=S.V s z) (g:=fun u => S.L u z.1)
    hs ht (fun u hu => ((S.DX s z (hi hu)).sub_const _).mono hi)
    (fun u hu => by simp only [map_sub,sub_add_cancel]; exact (S.DV s z (hi hu)).mono hi)
    ((S.cont.mono hi).clm_apply continuousOn_const)
  rwa [S.pos_start hs,S.vel_start hs,sub_self] at h

variable (hT : T ≤ 1) (hp : 1 ≤ P)
    (hc : ∀ u ∈ Icc 0 T, ‖S.L u‖ ≤ P)
    (hr : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, ‖S.response v u‖ ≤ P)
include hT hp hc hr

lemma X_le (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : E × E) :
    ‖S.X s z t‖ ≤ 3*P^2*‖z‖ := by
  have hp' : 0 ≤ P := zero_le_one.trans hp
  have hi (u) (hu : u ∈ Icc 0 T) : ‖S.response t u (S.L u z.1)‖ ≤ P*(P*‖z‖) :=
    ((S.response t u).le_opNorm _).trans (mul_le_mul (hr u hu t ht)
      (((S.L u).le_opNorm _).trans (mul_le_mul (hc u hu) (norm_fst_le z)
        (norm_nonneg _) hp')) (norm_nonneg _) hp')
  have hb := ((S.response t s).le_opNorm z.2).trans
    (mul_le_mul (hr s hs t ht) (norm_snd_le z) (norm_nonneg _) hp')
  have he := norm_sub_norm_le (S.X s z t) z.1
  rw [S.subtract_initial hs ht z] at he
  have hf := he.trans ((norm_add_le _ _).trans (add_le_add hb (integral_unit hT hs ht hi)))
  linarith only [hf,norm_fst_le z,
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) hp) (norm_nonneg z),
    mul_le_mul_of_nonneg_right (le_self_pow₀ (n:=2) hp (by decide)) (norm_nonneg z)]

lemma V_le (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : E × E) :
    ‖S.V s z t‖ ≤ 4*P^3*‖z‖ := by
  have hp' : 0 ≤ P := zero_le_one.trans hp
  have hi := uIcc_subset_Icc hs ht
  have ha (u) (hu : u ∈ Icc 0 T) : ‖S.L u (S.X s z u)‖ ≤ P*(3*P^2*‖z‖) :=
    ((S.L u).le_opNorm _).trans (mul_le_mul (hc u hu) (S.X_le hT hp hc hr hs hu z)
      (norm_nonneg _) hp')
  have h := integral_unit hT hs ht ha
  have he := segment_ftc (fun u hu => (S.DV s z (hi hu)).mono hi)
    ((S.cont.clm_apply (S.cx s z)).mono hi)
  rw [he,S.vel_start hs] at h
  linarith only [h,norm_sub_norm_le (S.V s z t) z.2,norm_snd_le z,
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=3) hp) (norm_nonneg z)]

theorem phase_bound (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖S.transfer t s‖ ≤ 4*P^3 := by
  have hp' : 0 ≤ P := zero_le_one.trans hp
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [Prod.norm_def]
  apply max_le _ (S.V_le hT hp hc hr hs ht z)
  apply (S.X_le hT hp hc hr hs ht z).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith [pow_le_pow_right₀ hp (by decide : 2 ≤ 3),sq_nonneg P]

end System
end
end NewtonI.Linear
