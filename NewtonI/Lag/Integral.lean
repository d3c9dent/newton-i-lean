-- Adapted from CoulombR3/Section3/LagIntegral.lean for the attractive comparison field.
import NewtonI.Lag.Peak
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

def edgeW (B : Coarse.Kit) (L : RoughSpatialField) (c : Circuit V)
    (C : ℝ) (p q : V → ℝ) (P : V → PhasePoint) (τ : V → ℝ) (i : V) :=
  WIntegrand C (p i) (q i)
    (fun s => (move B L s (P i)).1) (fun s => (move B L s (P i)).2)
    (fun s => (move B L s (P (c.pred i))).1) (fun s => (move B L s (P (c.pred i))).2)
    (τ i)

def cycleIntegral (B : Coarse.Kit) (L : RoughSpatialField) (c : Circuit V)
    (C R D : ℝ) (p q : V → ℝ) :=
  ∫⁻ τ in {τ | window B C D τ}, ∫⁻ P in boxPhase R V, ∏ i, edgeW B L c C p q P τ i

lemma test_eq (i : V) :
    edgeW B L c C p q P τ i = if diff B L c.pred τ P i ∈ box (C*p i) (C*q i)
      then ENNReal.ofReal (normW p q i) else 0 := by
  simp only [edgeW,WIntegrand,box_mem,diff,Prod.fst_sub,Prod.snd_sub,normW]

include g
lemma same_integral :
    ∫⁻ P in boxPhase R V, ∏ i, edgeW B L c C p q P τ i = phaseMass B L c C R p q τ := by
  rw [←lintegral_indicator boxPhase_m,phaseMass,
    ←lintegral_indicator_const (touch_m (C:=C) (R:=R) (τ:=τ) (p:=p) (q:=q) (B:=B) (L:=L) (c:=c))]
  apply lintegral_congr
  intro Z
  by_cases h : Z ∈ boxPhase R V
  · rw [indicator_of_mem h]
    by_cases d : ∀ i, diff B L c.pred τ Z i ∈ box (C*p i) (C*q i)
    · rw [indicator_of_mem (show Z ∈ touch B L c C R p q τ from ⟨h,d⟩)]
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (norm_pos g i).le)]
      exact Finset.prod_congr rfl fun i _ => (test_eq i).trans (ite_eq_left (d i))
    rw [indicator_of_notMem (show Z ∉ touch B L c C R p q τ from fun b => d b.2)]
    push Not at d
    obtain ⟨i,t⟩ := d
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((test_eq i).trans (ite_eq_right t))
  rw [indicator_of_notMem h,indicator_of_notMem (show Z ∉ touch B L c C R p q τ from fun b => h b.1)]

lemma same_cycle : cycleIntegral B L c C R D p q =
    ∫⁻ τ, {τ | window B C D τ}.indicator (phaseMass B L c C R p q) τ := by
  rw [lintegral_indicator window_m]
  exact lintegral_congr (fun _ => same_integral g)

end
end NewtonI.Lag
