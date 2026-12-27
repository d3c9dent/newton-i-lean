import NewtonI.Dress.Both
import NewtonI.Linear.Second

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Dress
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Interval
set_option maxRecDepth 3500
variable {a b t u v r M B p c d ξ : ℝ} {ι : Type} [Fintype ι]

open Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {T s : ℝ} {D : ι → Charge 0 b}
    {S : Linear.System 0 T E} {J : Linear.System 0 b E} {w : ℝ → ℝ → ℝ}

def correction (S : Linear.System 0 T E) (J : Linear.System 0 b E) (s : ℝ)
    (z : E × E) (u : ℝ) := (J.L u - S.L u) (J.X s z u)

structure Comparison (D : ι → Charge 0 b) (S : Linear.System 0 T E) (J : Linear.System 0 b E)
    (w : ℝ → ℝ → ℝ) (B : ℝ) : Prop where
  span : b ≤ T
  large : 1 ≤ B
  lower : ∀ s ∈ Icc 0 b, ∀ u ∈ Icc 0 b, 1 ≤ w s u
  upper : ∀ s ∈ Icc 0 b, ∀ u ∈ Icc 0 b, w s u ≤ B^2
  phase : ∀ s ∈ Icc 0 b, ∀ u ∈ Icc 0 b, ‖S.transfer u s‖ ≤ B
  change : ∀ u ∈ Icc 0 b, ‖J.L u - S.L u‖ ≤ total D u
  step : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b, ∀ u ∈ uIcc s t,
    2*w s u*‖S.response t u‖ * ‖J.L u - S.L u‖ ≤ w s t*|t-u| * total D u

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
lemma norm_on {a b : ℝ} (f : ℝ → E) :
    ‖∫ x in a..b, f x‖ ≤ ∫ x in min a b..max a b, ‖f x‖ := by
  rw [intervalIntegral.integral_of_le (min_le_max ..)]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc

namespace Comparison
variable (h : Comparison D S J w B)
include h
lemma sub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right h.span

lemma ct (s : ℝ) (z : E × E) : ContinuousOn (correction S J s z) (Icc 0 b) :=
  (J.cont.sub (S.cont.mono h.sub)).clm_apply (J.cx s z)

omit h in
lemma derivative (S : Linear.System 0 T E) (J : Linear.System 0 b E) (s : ℝ) (z : E × E) (hu : u ∈ Icc 0 b) :
    HasDerivWithinAt (J.V s z) (S.L u (J.X s z u)+correction S J s z u) (Icc 0 b) u := by
  apply (J.DV s z hu).congr_deriv
  simp [correction]

lemma position (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) (z : E × E) :
    J.X s z t = S.X s z t + ∫ u in s..t, S.response t u (correction S J s z u) := by
  have hsub := uIcc_subset_Icc hs ht
  have hh := S.forced_pos (h.sub hs) (h.sub ht)
    (fun _ hu => (J.DX s z (hsub hu)).mono hsub)
    (fun _ hu => (derivative S J s z (hsub hu)).mono hsub) ((h.ct s z).mono hsub)
  rw [J.pos_start hs,J.vel_start hs,Prod.mk.eta] at hh
  exact hh

lemma propagate (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) (z : E × E) :
    J.transfer t s z = S.transfer t s z +
      ∫ u in s..t, S.transfer t u (0,correction S J s z u) := by
  have hsub := uIcc_subset_Icc hs ht
  have hh := S.forced (h.sub hs) (h.sub ht)
    (fun _ hu => (J.DX s z (hsub hu)).mono hsub)
    (fun _ hu => (derivative S J s z (hsub hu)).mono hsub) ((h.ct s z).mono hsub)
  rw [J.pos_start hs,J.vel_start hs,Prod.mk.eta] at hh
  exact hh

end Comparison

end
end NewtonI.Dress
