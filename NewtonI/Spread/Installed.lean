-- Adapted from CoulombR3/Section3/SpreadInstalled.lean for Newton-I §8.7.
import NewtonI.Spread.Tensor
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

lemma installed_bin (j : I → PairBin N) (data : RoughFieldData B.Tbar B.T)
    (cp : 1 ≤ C) (hr : 0 ≤ R) (w : Valid C a b)
    (pd : 0 < D₁) (u₀ : D₁ ≤ 1) (l : Fintype.card V ≤ k) :
    (∫⁻ y, trunkAll N C j y * h.cost u v len B data.field C R D₁ a b y
      ∂((Measure.pi fun _ => volume).prod volume)) ≤
      Loop.allowance B data.field C R k * ENNReal.ofReal D₁⁻¹ := by
  unfold trunkAll
  by_cases e : ∀ i, Valid C (px (j i)) (qx (j i))
  · simp only [ite_eq_left e]
    refine (split_pins (F:=fun y => trunk C (px ∘ j) (qx ∘ j) y *
      h.cost u v len B data.field C R D₁ a b y) (Layout.trunk_m.mul h.cost_m)).le.trans ?_
    exact h.pinned (pp:=px ∘ j) (qq:=qx ∘ j) data cp hr e w pd u₀ l
  simp [e]

def penalty (N H : ℝ) (k : ℕ) := ENNReal.ofReal H ^ k * ((count N : ℝ≥0∞)^2)^k

include h
lemma seats (l : Fintype.card V ≤ k) : Fintype.card I ≤ k := by
  rw [Fintype.card_congr h.index]
  exact (Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun y => y ≠ h.root))).trans l

lemma bin_charge (p : 1 ≤ H) (l : Fintype.card V ≤ k) :
    ENNReal.ofReal H ^ Fintype.card I * (Fintype.card (I → PairBin N) : ℝ≥0∞) ≤ penalty N H k := by
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,←sq]
  push_cast
  have hk := h.seats l
  have h₁ : 1 ≤ ENNReal.ofReal H := by simpa using ENNReal.ofReal_le_ofReal p
  have h₂ : (1:ℝ≥0∞) ≤ (count N : ℝ≥0∞)^2 := one_le_pow₀ (by
    exact_mod_cast (show 1 ≤ count N from Nat.succ_pos _))
  exact mul_le_mul' (pow_le_pow_right₀ h₁ hk) (pow_le_pow_right₀ h₂ hk)
end Layout

end
end NewtonI.Spread
