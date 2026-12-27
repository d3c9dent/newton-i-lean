-- Adapted from CoulombR3/Section3/SpreadClock.lean for Newton-I §8.7.
import NewtonI.Spread.Phase
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume
variable {B : Coarse.Kit} {L : RoughSpatialField} {C R D₁ a b : ℝ}
    {data : RoughFieldData B.Tbar B.T} {p q τ : V → ℝ} {P : V → PhasePoint}
    {F : V → V} {s : Finset V} {K : ℝ≥0∞} {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]

namespace Loop
variable (c : Loop V)

def ok (B : Coarse.Kit) (C D₁ : ℝ) (τ : V → ℝ) :=
  (∀ i, τ i ∈ B.interval) ∧ window B C D₁ (skim c.rim τ)

lemma ok_m : MeasurableSet {τ | c.ok B C D₁ τ} := by
  simp only [ok,ofPred_and]
  refine MeasurableSet.inter ?_ ((window_m (B:=B) (C:=C) (D:=D₁)).preimage (skim_m c.rim))
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Icc

def test (B : Coarse.Kit) (L : RoughSpatialField) (C R D₁ : ℝ)
    (p q τ : V → ℝ) (P : V → PhasePoint) :=
  if c.ok B C D₁ τ then c.phase B L C R p q τ P else 0

def clock (B : Coarse.Kit) (L : RoughSpatialField) (C R D₁ : ℝ)
    (p q : V → ℝ) (t : c.rim → ℝ) :=
  {t | window B C D₁ t}.indicator (phaseMass B L c.circ C R (skim c.rim p) (skim c.rim q)) t

lemma clock_m : Measurable (c.clock B L C R D₁ p q) := phaseMass_m.indicator window_m

def tick (B : Coarse.Kit) : ℝ → ℝ≥0∞ := (B.interval).indicator fun _ => 1
lemma tick_m : Measurable (tick B) := measurable_const.indicator measurableSet_Icc

lemma point (data : RoughFieldData B.Tbar B.T) (g : Scales C p q) (τ : V → ℝ) :
    (∫⁻ P, c.test B data.field C R D₁ p q τ P) ≤
      (c.clock B data.field C R D₁ p q (skim c.rim τ) *
        ∏ i : {i // i ∉ c.rim}, tick B (τ i.val)) * leaf C ^ c.rem := by
  by_cases h : c.ok B C D₁ τ
  · simp only [test,ite_eq_left h,tick,indicator_of_mem (h.1 _),Finset.prod_const_one,mul_one,
      clock,indicator_of_mem (show skim c.rim τ ∈ {t | window B C D₁ t} from h.2)]
    exact c.fixed g data
  simp [test,h]

lemma distribute (data : RoughFieldData B.Tbar B.T) (g : Scales C p q) :
    (∫⁻ τ, ∫⁻ P, c.test B data.field C R D₁ p q τ P) ≤
      cycleIntegral B data.field c.circ C R D₁ (skim c.rim p) (skim c.rim q) *
        volume (B.interval) ^ c.rem * leaf C ^ c.rem := by
  refine (lintegral_mono (c.point (D₁:=D₁) (R:=R) data g)).trans_eq ?_
  rw [lintegral_mul_const' _ _ (by unfold leaf; finiteness),trim c.rim _ (fun _ => tick B) c.clock_m
    (fun _ => tick_m), same_cycle (c.skim_scales g)]
  have h : ∫⁻ t, tick B t = volume (B.interval) := by
    rw [tick,lintegral_indicator_const measurableSet_Icc,one_mul]
  simp only [h,Finset.prod_const,Finset.card_univ,rem,clock]
end Loop

end
end NewtonI.Spread
