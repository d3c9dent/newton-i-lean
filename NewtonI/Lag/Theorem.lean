-- Adapted from CoulombR3/Section3/LagTheorem.lean for the attractive comparison field.
import NewtonI.Lag.Integral
import NewtonI.Lag.Time
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Lag
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section3.Lag TreeVolume VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : Coarse.Kit} {data : RoughFieldData B.Tbar B.T} {L : RoughSpatialField}

open Kick
variable {c : Circuit V} {p q τ : V → ℝ} {P P' : V → PhasePoint}
    {Z Z' : PhasePoint} {F : V → V} {u₀ v₀ x₀ : R3}

variable (g : Scales C p q) (hr : 0 ≤ R) (ok : ∀ i, τ i ∈ B.interval)
    (d₁ : 0 < gap c τ i)

def constant (B : Coarse.Kit) (L : RoughSpatialField) (C R : ℝ) (n : ℕ) :=
  gapConst B L C R n * (2*C)^(n-2) * (B.T - -B.Tbar)

lemma normalize (pd : 0 < D) (n3 : 3 ≤ n) :
    timePrice B (gapConst B L C R n) C D n =
      constant B L C R n * D^((n:ℤ)-4) := by
  rw [show (n:ℤ)-4 = ((n-2:ℕ):ℤ)-(2:ℤ) by omega,zpow_sub₀ pd.ne',zpow_natCast,
    show D^(2:ℤ)=D^2 by norm_cast,timePrice,constant,mul_pow]
  ring

include g
lemma constant_nn : 0 ≤ constant B L C R n := by
  have cp := g.cp
  exact mul_nonneg (mul_nonneg (gap_nn g B L n) (by positivity))
    (sub_nonneg.mpr ((B.zero).1.trans (B.zero).2))

include hr
lemma integral_le (data : RoughFieldData B.Tbar B.T) (c : Circuit V) (pd : 0 < D) :
    cycleIntegral B data.field c C R D p q ≤ ENNReal.ofReal
      (constant B data.field C R (Fintype.card V) * D^((Fintype.card V:ℤ)-4)) := by
  obtain ⟨i,j,k,e⟩ := extremes q c.size
  rw [same_cycle g,←normalize pd c.size]
  refine time_cost (phaseMass_m.indicator window_m) pd (div_pos (g.vel i) (g.vel j))
    (gap_nn g B data.field _) g.cp (c.after_ne (c.after i)).symm ?_ ?_
  · intro τ h
    by_contra no
    exact h (indicator_of_notMem no _)
  intro τ
  by_cases h : window B C D τ
  · rw [indicator_of_mem h]
    exact by_gap g hr data e pd h
  rw [indicator_of_notMem h]
  exact bot_le

/-- Newton-I §8.6, l:lag. Edge scales can repeat. The integration domain includes both
signs of time. The same constant works for every gap and every assignment of scales. -/
theorem l_lag (data : RoughFieldData B.Tbar B.T) (c : Circuit V)
    (pd : 0 < D) (ld : D ≤ 1) :
    cycleIntegral B data.field c C R D p q ≤ ENNReal.ofReal
      (constant B data.field C R (Fintype.card V) * D^((Fintype.card V:ℤ)-4)) ∧
    cycleIntegral B data.field c C R D p q ≤ ENNReal.ofReal
      (constant B data.field C R (Fintype.card V) / D) := by
  have f := integral_le g hr data c pd
  refine ⟨f,f.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [div_eq_mul_inv,←zpow_neg_one]
  apply mul_le_mul_of_nonneg_left _ (constant_nn g)
  rw [←Real.rpow_intCast,←Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_ge pd ld (by exact_mod_cast (show (-1:ℤ) ≤ (Fintype.card V:ℤ)-4 by have := c.size;omega))

end
end NewtonI.Lag
