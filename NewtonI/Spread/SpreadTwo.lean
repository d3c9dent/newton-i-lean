-- Adapted from CoulombR3/Section3/SpreadSpreadTwo.lean for Newton-I §8.7.
import NewtonI.Spread.SpreadOne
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
variable {B : Coarse.Kit} [Short B] {L : RoughSpatialField} {C R D₁ a b : ℝ}
    {data : RoughFieldData B.Tbar B.T} {p q τ : V → ℝ} {P : V → PhasePoint}
    {F : V → V} {s : Finset V} {K : ℝ≥0∞} {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]

variable {o u v y : V} {tree : D.IsTree} {z : PhasePoint} {t : I → ℝ} {s₀ : ℝ}
    {x : I → PhasePoint} {a₀ : I ≃ {y : V // y ≠ o}}



variable {c J₀ H : ℝ} {ρ : I → RoughPin → ℝ≥0∞} {k₁ : ℕ}
    {len : 2 ≤ D.dist u v}

variable {W T A Y U E d r O m : ℝ} {i : PairBin N} {price : ℝ≥0∞} {s₁ : ℝ}
  {y₀ : Config I} {F₁ : ℝ}
namespace Layout
variable {h : Layout D I}

def priceBase (B : Coarse.Kit) (L : RoughSpatialField) (C R N H W F : ℝ)
    (k : ℕ) :=
  ENNReal.ofReal (2*postage H W F) * penalty N H k * Loop.allowance B L C R k

lemma cancel {K M : ℝ≥0∞} (pd : 0 < d) (w : 1 ≤ Y) (f : 1 ≤ F₁) (g : 1 ≤ H) :
    ENNReal.ofReal (charge H W F₁ Y U d) * (K * (M * ENNReal.ofReal (d/2)⁻¹)) =
      ENNReal.ofReal (2*postage H W F₁) * K * M * ENNReal.ofReal (Y * U^2) := by
  have h₁ := postage_pos g f W
  have h₂ := zero_lt_one.trans_le w
  rw [show (d/2)⁻¹ = 2/d by field_simp,charge]
  have m : ENNReal.ofReal (postage H W F₁ * Y * U ^ 2 * d) * ENNReal.ofReal (2/d) =
      ENNReal.ofReal (2*postage H W F₁) * ENNReal.ofReal (Y * U^2) := by
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  calc
    _ = ENNReal.ofReal (postage H W F₁ * Y * U ^ 2 * d) * ENNReal.ofReal (2/d) * (K*M) := by ac_rfl
    _ = _ := by rw [m]; ac_rfl

theorem spreadtwo (data : RoughFieldData B.Tbar B.T) (o : Sample N c W T r A)
    (cp : 1 ≤ C) (hr : 0 ≤ R) (l : Fintype.card V ≤ k) (good : 2*tall W ≤ C)
    (pay : 1 ≤ H) (w : 1 ≤ Y) (f : 1 ≤ F₁) (m : ∀ i, Measurable (ρ i))
    (fin : ∀ i y, ρ i y ≠ ⊤) (r₁ : ∀ i, Fits N W T r H (ρ i))
    (j : Bin N × PairBin N) :
    integrate (pinLaw ρ) (h.costAt u v len B data.field C R N H W F₁ Y U j) ≤
      priceBase B data.field C R N H W F₁ k * ENNReal.ofReal (Y*U^2) := by
  by_cases e : Bins N C U j.2 (bin N j.1)
  · have i := h.dominated (len:=len) data o cp hr e.valid (half_pos e.pos)
      (show bin N j.1/2 ≤ 1 by linarith [e.le]) l good pay m fin r₁
    unfold integrate
    simp_rw [costAt_eq j e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul' le_rfl i).trans_eq (cancel e.pos w f pay)
  simp [integrate,costAt,paidAt,e]
end Layout

end
end NewtonI.Spread
