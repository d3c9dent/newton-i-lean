import CoulombR3.Section1.Weights
import CoulombR3.Section1.GroupOps

/-!
# Adjoining a characteristic to a test group

Section 1.3 applies the occupation-time estimate to a probe test group together with one
independent characteristic treated as a singleton class.  This file constructs that combined
`GroupSystem`.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1
namespace TestGroup

variable {k : ℕ} (TG : TestGroup k)

/-- A `TestGroup` together with one external characteristic `(Y,U)` as a new singleton class.
The new class has `g = B = 0`, `u = v = U`, and force `F(t) = E(t,Y(t))`. -/
noncomputable def appendCharacteristic (E : ℝ → R3 → R3)
    (hE_old : ∀ i, ∀ t ∈ TG.J, TG.F i t = E t (TG.x i t))
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ TG.L₀ * ‖x - y‖)
    (Y U : ℝ → R3)
    (hY_cont : ContinuousOn Y TG.J)
    (hU_cont : ContinuousOn U TG.J)
    (hY_int : ∀ a ∈ TG.J, ∀ b ∈ TG.J, Y b - Y a = ∫ t in a..b, U t)
    (hU_int : ∀ a ∈ TG.J, ∀ b ∈ TG.J, U b - U a = ∫ t in a..b, E t (Y t))
    (hFY_cont : ContinuousOn (fun t => E t (Y t)) TG.J) :
    GroupSystem (k + 1) := by
  classical
  have hF_int : IntervalIntegrable (fun t => E t (Y t)) volume TG.t₀ TG.t₁ := by
    refine ContinuousOn.intervalIntegrable_of_Icc TG.ht ?_
    simpa only [GroupSystem.J] using hFY_cont
  have hB_int : IntervalIntegrable (fun _ : ℝ => (0 : R3)) volume TG.t₀ TG.t₁ :=
    intervalIntegrable_const
  refine GroupSystem.appendSingleton TG.toGroupSystem Y U U (fun _ => 0)
    (fun t => E t (Y t)) (fun _ => 0) hY_cont hU_cont ?_ hY_int ?_ hF_int hB_int ?_
  · intro t ht
    simp
  · intro a ha b hb
    simpa using hU_int a ha b hb
  · intro i t ht
    rw [hE_old i t ht]
    simpa using hE_lip t (TG.x i t) (Y t)

end TestGroup
end Section1
end CoulombR3
