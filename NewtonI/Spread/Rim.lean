-- Adapted from CoulombR3/Section3/SpreadRim.lean for Newton-I §8.7.
import NewtonI.Spread.Clock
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

def allowance (B : Coarse.Kit) (L : RoughSpatialField) (C R : ℝ) (l : ℕ) :=
  ∑ i ∈ Finset.range (l+1), ∑ j ∈ Finset.range (l+1),
    ENNReal.ofReal (NewtonI.Lag.constant B L C R i) * volume (B.interval) ^ j * leaf C ^ j

lemma allowance_fin (B : Coarse.Kit) (L : RoughSpatialField) (C R : ℝ) (l : ℕ) :
    allowance B L C R l ≠ ⊤ := by
  unfold allowance leaf Coarse.Kit.interval
  refine ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun j _ => ?_
  rw [Real.volume_Icc]
  finiteness

lemma tree_cost (g : Scales C p q) (hr : 0 ≤ R) (data : RoughFieldData B.Tbar B.T)
    (pd : 0 < D₁) (u : D₁ ≤ 1) (l : Fintype.card V ≤ k) :
    (∫⁻ τ, ∫⁻ P, c.test B data.field C R D₁ p q τ P) ≤
      allowance B data.field C R k * ENNReal.ofReal D₁⁻¹ := by
  refine (c.distribute data g).trans ?_
  have m := (NewtonI.Lag.l_lag (c.skim_scales g) hr data c.circ pd u).2
  rw [div_eq_mul_inv, ENNReal.ofReal_mul' (by positivity)] at m
  refine (mul_le_mul' (mul_le_mul' m le_rfl) le_rfl).trans ?_
  have i : Fintype.card c.rim ∈ Finset.range (k+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Fintype.card_le_of_injective
      (fun i : c.rim => i.val) Subtype.val_injective).trans l))
  have j : c.rem ∈ Finset.range (k+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Fintype.card_le_of_injective
      (fun i : {i // i ∉ c.rim} => i.val) Subtype.val_injective).trans l))
  refine le_trans (le_of_eq ?_) (mul_le_mul' (le_trans (Finset.single_le_sum
    (f:=fun j => ENNReal.ofReal (NewtonI.Lag.constant B data.field C R (Fintype.card c.rim)) *
      volume (B.interval) ^ j * leaf C ^ j) (fun _ _ => bot_le) j)
      (Finset.single_le_sum (f:=fun i => ∑ j ∈ Finset.range (k+1),
        ENNReal.ofReal (NewtonI.Lag.constant B data.field C R i) * volume (B.interval) ^ j * leaf C ^ j)
        (fun _ _ => bot_le) i)) le_rfl)
  ac_rfl
end Loop

end
end NewtonI.Spread
