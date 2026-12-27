-- Adapted from CoulombR3/Section3/SpreadLeaves.lean for Newton-I §8.7.
import NewtonI.Spread.Prune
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

def ringPart (B : Coarse.Kit) (L : RoughSpatialField) (C R : ℝ)
    (p q τ : V → ℝ) (Y : c.rim → PhasePoint) :=
  (boxPhase R c.rim).indicator (fun Z =>
    ∏ i : c.rim, atom C (p i) (q i) (diff B L c.circ.pred (skim c.rim τ) Z i)) Y

lemma ringPart_m : Measurable (c.ringPart B L C R p q τ) := by
  refine Measurable.indicator (Finset.measurable_prod _ fun i _ => (atom_m ..).comp ?_) boxPhase_m
  exact ((move_m B L).comp (measurable_const.prodMk (measurable_pi_apply i))).sub
    ((move_m B L).comp (measurable_const.prodMk (measurable_pi_apply (c.circ.pred i))))

lemma skim_scales (g : Scales C p q) :
    Scales C (skim c.rim p) (skim c.rim q) :=
  ⟨g.one,fun i => g.pos i,fun i => g.vel i,fun i => g.le i,fun i => g.cap i⟩

lemma ringPart_sum (g : Scales C p q) :
    (∫⁻ Y, c.ringPart B L C R p q τ Y) =
      phaseMass B L c.circ C R (skim c.rim p) (skim c.rim q) (skim c.rim τ) := by
  rw [←same_integral (c.skim_scales g),←lintegral_indicator boxPhase_m]
  apply lintegral_congr
  intro Y
  unfold ringPart
  by_cases h : Y ∈ boxPhase R c.rim
  · rw [indicator_of_mem h,indicator_of_mem h]
    apply Finset.prod_congr rfl
    intro i _
    rw [test_eq]
    rfl
  rw [indicator_of_notMem h,indicator_of_notMem h]

def rem (c : Loop V) := Fintype.card {i // i ∉ c.rim}

def leaves (c : Loop V) (B : Coarse.Kit) (L : RoughSpatialField) (C R : ℝ)
    (p q τ : V → ℝ) (P : V → PhasePoint) :=
  c.ringPart B L C R p q τ (skim c.rim P) *
    ∏ i : {i // i ∉ c.rim}, atom C (p i.val) (q i.val) (P i.val)

lemma leaves_m : Measurable (c.leaves B L C R p q τ) :=
  (c.ringPart_m.comp (skim_m _)).mul
    (Finset.measurable_prod _ fun i _ => (atom_m ..).comp (measurable_pi_apply i.val))

lemma leaves_sum (g : Scales C p q) :
    (∫⁻ P, c.leaves B L C R p q τ P) ≤
      phaseMass B L c.circ C R (skim c.rim p) (skim c.rim q) (skim c.rim τ) * leaf C ^ c.rem := by
  unfold leaves
  rw [trim c.rim _ (fun i => atom C (p i) (q i)) (c.ringPart_m) (fun _ => atom_m ..),c.ringPart_sum g]
  apply mul_le_mul_right
  simpa [rem] using Finset.prod_le_prod (s:=Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset {j // j ∉ c.rim})) =>
      atom_cost g.one (g.pos i.val) (g.vel i.val) (g.cap i.val))
end Loop

end
end NewtonI.Spread
