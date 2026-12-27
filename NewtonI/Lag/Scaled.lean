-- Adapted from CoulombR3/Section3/LagScaled.lean for the attractive comparison field.
import NewtonI.Lag.Normalize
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

def phaseMass (B : Coarse.Kit) (L : RoughSpatialField) (c : Circuit V)
    (C R : ℝ) (p q τ : V → ℝ) :=
  ENNReal.ofReal (∏ i, normW p q i) * volume (touch B L c C R p q τ)

lemma phaseMass_m : Measurable (phaseMass B L c C R p q) := by
  apply measurable_const.mul
  exact measurable_measure_prodMk_left touch_joint

include g d₁
lemma scale_eq (qp : 0 < Q) :
    (∏ j, normW p q j) *
      (firstPrice c C p τ i * (width c q i / Q)^3 *
      content R R * ∏ k ∈ c.trail i, rate B L C p q k) =
      fixedConst B L C R (Fintype.card V) * (∏ k, (q k)^2) /
        (Q^3 * (weighted c q τ i)^3) := by
  have l : (∏ k ∈ c.trail i, normW p q k) * (∏ k ∈ c.trail i, rate B L C p q k) =
      trailConst B L C (Fintype.card V)^(Fintype.card V-2) * ∏ k ∈ c.trail i,(q k)^2 := by
    rw [←Finset.prod_mul_distrib]
    simp_rw [simple g,Finset.prod_mul_distrib,Finset.prod_const,length]
  rw [trim c i (normW p q),trim c i (fun j => (q j)^2)]
  calc
    _ = ((normW p q i * normW p q (c.after i)) * firstPrice c C p τ i * (width c q i / Q)^3) *
        content R R * ((∏ k ∈ c.trail i, normW p q k) * (∏ k ∈ c.trail i, rate B L C p q k)) := by ring
    _ = _ := by rw [first_scale g d₁ qp,l,fixedConst];ring

include hr ok in
lemma scaled (data : RoughFieldData B.Tbar B.T)
    (maxi : ∀ i, q i ≤ Q) (top : ∃ i, q i = Q) :
    phaseMass B data.field c C R p q τ ≤
      ENNReal.ofReal (fixedConst B data.field C R (Fintype.card V) * (∏ k, (q k)^2) /
        (Q^3 * (weighted c q τ i)^3)) := by
  have qp := (g.vel i).trans_le (maxi _)
  have a : 0 ≤ firstPrice c C p τ i :=
    content_nn (mul_pos g.cp (g.pos _)).le
      (div_nonneg (mul_nonneg (by norm_num) (mul_pos g.cp (g.pos _)).le) d₁.le)
  have u : 0 ≤ (width c q i / Q)^3 :=
    pow_nonneg (div_nonneg ((g.vel i).le.trans (le_max_left ..)) qp.le) _
  have v (k : V) (_ : k ∈ c.trail i) : 0 ≤ rate B data.field C p q k :=
    content_nn (mul_pos g.cp (g.pos _)).le (wide_pos g _ _ _).le
  have l := mul_nonneg a u
  rw [←scale_eq g d₁ qp,ENNReal.ofReal_mul (Finset.prod_nonneg (fun j _ => (norm_pos g j).le)),
    ENNReal.ofReal_mul (mul_nonneg l (content_nn hr hr)),ENNReal.ofReal_mul l,
    ENNReal.ofReal_mul a,ENNReal.ofReal_prod_of_nonneg v]
  exact mul_le_mul' le_rfl (fixed_volume g hr ok d₁ data maxi top)

end
end NewtonI.Lag
