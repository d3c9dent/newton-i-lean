-- Adapted from CoulombR3/Section3/SpreadSpreadOne.lean for Newton-I §8.7.
import NewtonI.Spread.Both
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

structure Gates (B : Coarse.Kit) (L : RoughSpatialField) (C E W : ℝ) : Prop where
  high : 6 ≤ C
  adj : E ≤ C
  grow : widen B L E ≤ C
  size : 2*tall W ≤ C
  low : 1 ≤ E

theorem spreadone (o : Sample N c W T r A) (g : Gates B L C E W) (p : Risk N U)
    (w : 1 ≤ Y) (f : 1 ≤ F₁) (b₁ : 1 ≤ H) (mp : 0 < m)
    (j : Bin N × PairBin N)
    (x : Valid C (px j.2) (qx j.2)) (y : qx j.2 ≤ tall W)
    (z : N^(-(1/3:ℝ)) ≤ 2*qx j.2) (k : m⁻¹ ≤ F₁*Y*bin N j.1)
    (l : price ≤ ENNReal.ofReal (H/(px j.2^3*qx j.2)))
    (hit : h.Hit u v len B L E R (bin N j.1)
      (smallSide N U (bin N j.1) j.2) (otherSide N U j.2) y₀ s₁) :
    ENNReal.ofReal (m⁻¹*N⁻¹)*price ≤ h.paidAt u v len B L C R N H W F₁ Y U j y₀ s₁ ∨
    1 ≤ h.costAt u v len B L C R N H W F₁ Y U j y₀ := by
  have dp := bin_pos o.pn j.1
  have ds : bin N j.1 ≤ 2 := by linarith [(Loop.short _ hit.active).2]
  have h₁ := g.size
  have h₂ := g.high
  have ok := bins o.one p dp ds h₂ x (by linarith)
  have up := p.pos o.pn
  rcases le_or_gt (bin N j.1*U) (px j.2) with q|q
  · left
    have hit₁ := hit.large dp h₂ g.adj ok.valid.left ok.valid.right
    refine (mul_le_mul' le_rfl l).trans ?_
    have np := o.pn
    have gp := postage_pos b₁ f W
    have yp := zero_lt_one.trans_le w
    simp only [paidAt,ite_eq_left ok,hit₁]
    simp only [smallSide,max_eq_left q,otherSide]
    rw [←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by unfold charge; positivity)]
    exact ENNReal.ofReal_le_ofReal (large_charge o.one p x.right x.left z w f b₁ dp mp k W)
  right
  rw [costAt_eq j ok]
  have a : smallSide N U (bin N j.1) j.2 = bin N j.1*U := max_eq_right q.le
  have n := hit.small dp h₂ g.low g.grow ok.valid.left ok.valid.right (by
    rw [a,otherSide];exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left x.right.le) dp.le)
  refine (sustained ok.valid.left ok.valid.right _ n).trans (mul_le_mul' ?_ le_rfl)
  rw [a]
  exact ENNReal.ofReal_le_ofReal (small_charge up dp ds w f b₁ ok.valid.right (add_le_add y p.hi))
end Layout

end
end NewtonI.Spread
