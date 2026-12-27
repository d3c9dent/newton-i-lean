import NewtonI.Transfer.Polynomial

/-! A common profile for all perturbations with the same upper bound.
The profile and the powers are chosen before the perturbation. -/
open MeasureTheory Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Transfer
open Linear
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {T b M C H B τ : ℝ} {p : ℕ}
    {S : Linear.System 0 T E} {y : ℝ → R3}

structure Stable (P : Profile T b M p) (S : Linear.System 0 T E) (B : ℝ) : Prop where
  basic : Controls P S
  added : ∀ (L : ℝ → Endo E) (hc : ContinuousOn L (Icc 0 T)),
    (∀ v ∈ Icc 0 T, ‖L v‖ ≤ B) → Controls P (S.perturb L hc)

structure Robust (P : Profile T b M p) (S : Linear.System 0 T R3) (B : ℝ) : Prop where
  relative : Stable P S B
  joint : Stable P S.withCentre B

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
lemma perturbed_coefficient (hl : ∀ t ∈ Icc 0 T, ‖S.L t‖ ≤ H + 4/‖y t‖^3)
    {L : ℝ → Endo E} (hc : ContinuousOn L (Icc 0 T))
    (hL : ∀ t ∈ Icc 0 T, ‖L t‖ ≤ B) :
    ∀ t ∈ Icc 0 T, ‖(S.perturb L hc).L t‖ ≤ H+B+4/‖y t‖^3 := by
  intro t ht
  apply (norm_add_le _ _).trans
  linarith [hl t ht,hL t ht]

lemma stable_of_added (P : Profile T b M p) (hB : 0 ≤ B)
    (ha : ∀ (L : ℝ → Endo E) (hc : ContinuousOn L (Icc 0 T)),
      (∀ v ∈ Icc 0 T, ‖L v‖ ≤ B) → Controls P (S.perturb L hc)) :
    Stable P S B := by
  have he : S.perturb (fun _ => 0) continuousOn_const = S := by
    unfold Linear.System.perturb
    simp
  exact ⟨he ▸ ha (fun _ => 0) continuousOn_const (fun _ _ => by simpa using hB),ha⟩

namespace Envelope
variable (e : Envelope T b τ y) (hm : 1 ≤ M) (hd : exponent (H+B)+1 ≤ p)

def padded (hm : 1 ≤ M) (hd : exponent (H+B)+1 ≤ p) : Profile T b M p where
  Ω _ := 1
  amp := D b τ (H+B)
  cont := continuousOn_const
  lower _ _ := le_rfl
  upper _ _ := one_le_pow₀ (by linarith [e.large] : 1 ≤ b)
  square := (e.profile (H+B)).square.trans hm
  amp_ge := (e.profile (H+B)).amp_ge
  amp_symm := (e.profile (H+B)).amp_symm
  amp_prod S l r hl hr hs := ((e.profile (H+B)).amp_prod S l r hl hr hs).trans
    (pow_le_pow_right₀ (by linarith [e.large]) hd)
  alternative := Or.inl (fun _ => rfl)

lemma padded_controls (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hl : ∀ t ∈ Icc 0 T, ‖S.L t‖ ≤ H + 4/‖y t‖^3) :
    Stable (e.padded hm hd) S B := by
  apply stable_of_added _ hB
  intro L hc hL
  have ha := e.perturb S hH hl hB L hc hL
  constructor
  · intro s hs t ht
    apply (ha.response s hs t ht).trans
    change 1*|t-s| *1*1*D b τ (H+B) s t ≤ M*|t-s| *1*1*D b τ (H+B) s t
    have hn : 0 ≤ D b τ (H+B) s t := zero_le_one.trans ((e.profile (H+B)).amp_ge s hs t ht)
    simp only [mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (abs_nonneg _)) hn
  · intro s hs t ht
    exact (ha.phase s hs t ht).trans (pow_le_pow_right₀ (by linarith [e.large]) hd)

lemma robust {R : Linear.System 0 T R3} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hl : ∀ t ∈ Icc 0 T, ‖R.L t‖ ≤ H + 4/‖y t‖^3) :
    Robust (e.padded hm hd) R B :=
  ⟨e.padded_controls hm hd hH hB hl,
    e.padded_controls hm hd hH hB (fun t ht => (R.centre_le t).trans (hl t ht))⟩
end Envelope
end
end NewtonI.Transfer
