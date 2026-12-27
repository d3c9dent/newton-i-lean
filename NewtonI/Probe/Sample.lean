import NewtonI.Background
import CoulombR3.Section1.ProbeFubini
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.Probe and ProbeMeasurable.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

namespace NewtonSample

variable {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- For a fixed deterministic probe path `X`, the distance `r(t,·)` is measurable. -/
lemma measurable_probeR (S : NewtonSample B N Ω) (X : ℝ → R3) (j : Fin N) (t : ℝ) :
    Measurable (fun ω => probeR X (fun u => S.Y j u ω) t) := by
  unfold probeR
  simpa using (measurable_const.sub (S.measurable_Y j t)).norm

/-- For a fixed deterministic probe velocity `X'`, the cutoff `b(t,·)` is measurable. -/
lemma measurable_probeB (S : NewtonSample B N Ω) (R : ℝ) (X' : ℝ → R3)
    (j : Fin N) (t : ℝ) :
    Measurable (fun ω => probeB R X' (fun u => S.U j u ω) t) := by
  unfold probeB
  have h : Measurable (fun ω => ‖X' t - S.U j t ω‖) :=
    (measurable_const.sub (S.measurable_U j t)).norm
  exact measurable_const.min (measurable_const.max h)

/-- For a fixed deterministic probe velocity `X'`, the cutoff `d(t,·)` is measurable. -/
lemma measurable_probeD (S : NewtonSample B N Ω) (R : ℝ) (X' : ℝ → R3)
    (j : Fin N) (t : ℝ) :
    Measurable (fun ω => probeD R X' (fun u => S.U j u ω) t) := by
  unfold probeD
  exact measurable_const.div (S.measurable_probeB R X' j t)

end NewtonSample
noncomputable def pullIntegral (X X' : ℝ → R3) (Y U : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) : R3 :=
  ∫ t in J' ∩ {t | probeD R X' U t ≤ probeR X Y t}, gravity (X t - Y t)

/-- The random (sample-dependent) bounds `(eq:count)`, `(eq:abs)`, `(eq:signed)` for a fixed
probe member `(X,X')`, a fixed family of characteristics `(Y_j,U_j)`, and a fixed scale `R`
and prefix `[0,s]`.  They hold for every closed `J' ⊆ [0,s]` of length at most `h`. -/
noncomputable def pullWindow (B : NewtonBackground) {N : ℕ}
    (X X' : ℝ → R3) (Y U : Fin N → ℝ → R3) (R s C : ℝ) : Prop :=
  ∀ J' : Set ℝ, IsTestInterval s (probeH N) J' →
    ((probeHits X X' Y U R J').card : ℝ) ≤ C * (N : ℝ) * R ^ 2 * probeH N ∧
    (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (Y j) (U j) R J' 2) ≤
      C * probeH N ∧
    (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (Y j) (U j) R J' 3) ≤
      C * probeLog N * probeH N ∧
    ‖(N : ℝ)⁻¹ • (∑ j : Fin N, pullIntegral X X' (Y j) (U j) R J')
        - ∫ t in J', B.E t (X t)‖ ≤ C * R * probeLog N * probeH N


lemma measurable_gravity : Measurable (gravity : R3 → R3) :=
  CoulombR3.Section1.measurable_coulombK.neg

end NewtonI
