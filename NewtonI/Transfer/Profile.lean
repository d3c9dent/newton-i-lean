import NewtonI.Transfer.Envelope
import NewtonI.Linear.Second

/-! Statement of (omega) and (binarykernel). A profile may be used for
different second-order systems. M and p are fixed before b is varied. -/
open MeasureTheory Set Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Transfer
open Linear
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {T b τ B s t M : ℝ} {p : ℕ} {y : ℝ → R3}

structure Profile (T b M : ℝ) (p : ℕ) where
  Ω : ℝ → ℝ
  amp : ℝ → ℝ → ℝ
  cont : ContinuousOn Ω (Icc 0 T)
  lower : ∀ t ∈ Icc 0 T, 1 ≤ Ω t
  upper : ∀ t ∈ Icc 0 T, Ω t ≤ b^p
  square : (∫ t in Icc 0 T, Ω t ^ 2) ≤ M
  amp_ge : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, 1 ≤ amp s t
  amp_symm : ∀ s t, amp s t = amp t s
  amp_prod : ∀ {ι : Type} (S : Finset ι) (l r : ι → ℝ),
    (∀ i ∈ S, l i ∈ Icc 0 T) → (∀ i ∈ S, r i ∈ Icc 0 T) →
    (↑S : Set ι).PairwiseDisjoint (fun i => Ioo (min (l i) (r i)) (max (l i) (r i))) →
    ∏ i ∈ S, amp (l i) (r i) ≤ b^p
  alternative : (∀ t, Ω t = 1) ∨ (∀ s t, amp s t = 1)

structure Controls (P : Profile T b M p) (S : Linear.System 0 T E) : Prop where
  response : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
    ‖S.response t s‖ ≤ M*|t-s| *P.Ω t*P.Ω s*P.amp s t
  phase : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖S.transfer t s‖ ≤ b^p

namespace Envelope
variable (e : Envelope T b τ y)
def profile (B : ℝ) : Profile T b 1 (exponent B + 1) where
  Ω _ := 1
  amp := D b τ B
  cont := continuousOn_const
  lower _ _ := le_rfl
  upper _ _ := one_le_pow₀ (by linarith [e.large] : 1 ≤ b)
  square := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (e.time.1.trans e.time.2),
      intervalIntegral.integral_const,one_pow,smul_eq_mul,mul_one,sub_zero]
    exact e.short
  amp_ge s _ t _ := factor_ge (cutoff_pos e.large) τ _ s t
  amp_symm := gain_comm _
  amp_prod S l r hl hr hd := (D_product e.large e.short e.time B S l r hl hr hd).trans
    (pow_le_pow_right₀ (by linarith [e.large]) (Nat.le_succ _))
  alternative := Or.inl (fun _ => rfl)

include e
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem coefficient (hB : 0 ≤ B) (ht : t ∈ Icc 0 T)
    {A : Endo E} (ha : ‖A‖ ≤ B+4/‖y t‖^3) (x : E) :
    (width (cutoff b) τ t)^2 * ‖A x‖ ≤ amplitude B * ‖x‖ := by
  have hw := width_pos (cutoff_pos e.large) τ t
  have hr := e.rad t ht
  have hp : 0 < ‖y t‖^3 := by linarith [sq_pos_of_pos hw]
  have hsq := pow_le_pow_left₀ hw.le (width_le e.large e.short e.time ht) 2
  have h₁ : width (cutoff b) τ t ^ 2 * (4 / ‖y t‖^3) ≤ 128 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]; linarith
  apply (mul_le_mul_of_nonneg_left (A.le_opNorm x) (sq_nonneg _)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans
  unfold amplitude
  linarith [mul_le_mul_of_nonneg_right hsq hB]

theorem scaled (S : Linear.System 0 T E) (hB : 0 ≤ B)
    (hL : ∀ t ∈ Icc 0 T, ‖S.L t‖ ≤ B + 4/‖y t‖^3) (s : ℝ) (z : E × E) :
    Scaled (cutoff b) τ (amplitude B) 0 T (S.X s z) (S.V s z) (fun t => S.L t (S.X s z t)) :=
  ⟨cutoff_pos e.large,by unfold amplitude; positivity,fun _ => S.DX s z,fun _ => S.DV s z,
    fun t ht => e.coefficient hB ht (hL t ht) _⟩

theorem controls (S : Linear.System 0 T E) (hB : 0 ≤ B)
    (hL : ∀ t ∈ Icc 0 T, ‖S.L t‖ ≤ B + 4/‖y t‖^3) :
    Controls (e.profile B) S := by
  have hp : 0 < b := by linarith [e.large]
  constructor
  · intro s hs t ht
    change ‖S.response t s‖ ≤ 1*|t-s| *1*1*D b τ B s t
    rw [one_mul,mul_one,mul_one]
    have hD : 0 ≤ D b τ B s t := zero_le_one.trans (factor_ge (cutoff_pos e.large) _ _ _ _)
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    have h := (e.scaled S hB hL s (0,z)).impulse hs ht (S.pos_start hs _)
    rw [S.vel_start hs] at h
    exact h
  · intro s hs t ht
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    have hst : |t-s| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [e.short,ht.2,hs.1],by linarith [e.short,hs.2,ht.1]⟩
    have h := (e.scaled S hB hL s z).phase (cutoff_le e.large) hst hs ht
    rw [S.pos_start hs,S.vel_start hs] at h
    rw [Prod.norm_def]
    apply (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans
    apply h.trans
    rw [pow_succ,mul_assoc]
    exact mul_le_mul (phase_cost e.large e.short e.time _ hs ht)
      (by linarith [norm_fst_le z,norm_snd_le z,mul_le_mul_of_nonneg_right e.large (norm_nonneg z)])
      (by positivity) (by positivity)

end Envelope
end
end NewtonI.Transfer
