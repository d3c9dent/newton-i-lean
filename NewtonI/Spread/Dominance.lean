-- Adapted from CoulombR3/Section3/SpreadDominance.lean for Newton-I §8.7.
import NewtonI.Spread.Installed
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

variable {o u v y : V} {tree : D.IsTree} {z : PhasePoint} {t : I → ℝ} {s₀ : ℝ}
    {x : I → PhasePoint} {a₀ : I ≃ {y : V // y ≠ o}}



variable {c J₀ H : ℝ} {ρ : I → RoughPin → ℝ≥0∞} {k₁ : ℕ}
    {len : 2 ≤ D.dist u v}

variable {T A W r : ℝ} 
namespace Layout
variable (h : Layout D I)

theorem dominated (data : RoughFieldData B.Tbar B.T)
    (o : Sample N c W T r A) (cp : 1 ≤ C) (hr : 0 ≤ R) (w : Valid C a b)
    (pd : 0 < D₁) (u₀ : D₁ ≤ 1) (l : Fintype.card V ≤ k)
    (good : 2*tall W ≤ C) (pay : 1 ≤ H) (m : ∀ i, Measurable (ρ i))
    (fin : ∀ i y, ρ i y ≠ ⊤) (r₁ : ∀ i, Fits N W T r H (ρ i)) :
    integrate (pinLaw ρ) (h.cost u v len B data.field C R D₁ a b) ≤
      penalty N H k * (Loop.allowance B data.field C R k * ENNReal.ofReal D₁⁻¹) := by
  let f := h.cost u v len B data.field C R D₁ a b
  have mf : Measurable f := h.cost_m
  let μ := (Measure.pi fun _ : I => (volume : Measure RoughPin)).prod (volume : Measure PhasePoint)
  let g := fun j : I → PairBin N => fun y => trunkAll N C j y * f y
  have mg (j) : Measurable (g j) := (trunkAll_m j).mul mf
  have mf' := charged m mf
  rw [separate m fin mf,←split_pins mf']
  refine le_trans (b:=∫⁻ y, ENNReal.ofReal H ^ Fintype.card I * (∑ j, g j y) ∂μ)
    (lintegral_mono fun y => one_trunk o r₁ pay good y f) ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun j _ => mg j)),
    lintegral_finsetSum _ (fun j _ => mg j)]
  have e (j) : ∫⁻ y, g j y ∂μ ≤ Loop.allowance B data.field C R k * ENNReal.ofReal D₁⁻¹ :=
    h.installed_bin j data cp hr w pd u₀ l
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => e j)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul' (h.bin_charge pay l) le_rfl
end Layout

end
end NewtonI.Spread
