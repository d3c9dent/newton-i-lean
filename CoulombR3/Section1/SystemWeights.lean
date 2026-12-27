import CoulombR3.Section1.Secant

/-!
# Pair weights for arbitrary finite groups

Section 1.4 defines the pair weights \eqref{eq:w} along the exact physical system, without the
test-group hypotheses.  This file provides the same definitions for an arbitrary
`GroupSystem` (they agree with the `TestGroup` versions on test groups).
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1
namespace GroupSystem

variable {k : ℕ} (S : GroupSystem k)

/-- Relative velocity `v_{ij}(t) = v_i(t) - v_j(t)`. -/
noncomputable def vRel (i j : Fin k) (t : ℝ) : R3 :=
  S.v i t - S.v j t

/-- Combined phase-space distance scale `q_{ij} = min (1) (r + |v_i-v_j| + (Nr)⁻¹ᐟ²)`. -/
noncomputable def qScale (i j : Fin k) (t : ℝ) : ℝ :=
  min 1 (S.r i j t + ‖S.vRel i j t‖ + (Real.sqrt (S.N * S.r i j t))⁻¹)

/-- Singular integral `D_{ij}(J') = N⁻¹ ∫_{J'} r^{-3}`. -/
noncomputable def D_int (i j : Fin k) (J' : Set ℝ) : ℝ :=
  S.N⁻¹ * ∫ t in J', (S.r i j t ^ 3)⁻¹

/-- Integrated pair impulse `I_{ij}(J') = N⁻¹ ∫_{J'} r^{-2}`. -/
noncomputable def I_int (i j : Fin k) (J' : Set ℝ) : ℝ :=
  S.N⁻¹ * ∫ t in J', (S.r i j t ^ 2)⁻¹

/-- Weighted singular integral `W_{ij}(J') = N⁻¹ ∫_{J'} (1+|log q|)^2/(r^3 q)`. -/
noncomputable def W_int (i j : Fin k) (J' : Set ℝ) : ℝ :=
  S.N⁻¹ * ∫ t in J', (1 + |Real.log (S.qScale i j t)|) ^ 2 /
    (S.r i j t ^ 3 * S.qScale i j t)

/-- Block weight `w_l(s)` defined in \eqref{eq:w}, with the convention `w_0 = 0`. -/
noncomputable def blockWeight (i j : Fin k) (T A₀ : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then 0
  else (A₀ * Real.log S.N)⁻¹ *
    ((if l = 1 then (S.N * S.r i j 0 ^ 2 * S.qScale i j 0 ^ 2)⁻¹ else 0) +
      (blockLen T S.N)⁻¹ * S.I_int i j (blockTrunc T S.N S.t₁ l) +
      S.W_int i j (blockTrunc T S.N S.t₁ l))

/-- Total weight `w(s) = ∑_{l=1}^m w_l(s)` defined in \eqref{eq:w}. -/
noncomputable def totalWeight (i j : Fin k) (T A₀ : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (blockCount S.N), S.blockWeight i j T A₀ l

end GroupSystem
end Section1
end CoulombR3
