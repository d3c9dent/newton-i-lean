-- Adapted from CoulombR3/Section3/SpreadBoth.lean for Newton-I §8.7.
import NewtonI.Spread.Toll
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

structure Bins (N C U : ℝ) (i : PairBin N) (d : ℝ) : Prop where
  valid : Valid C (smallSide N U d i) (otherSide N U i)
  pos : 0 < d
  le : d ≤ 2

lemma bins (one : 1 ≤ N) (p : Risk N U) (pd : 0 < d) (ds : d ≤ 2)
    (c : 6 ≤ C) (g : Valid C (px i) (qx i)) (t : qx i + 1 ≤ C) :
    Bins N C U i d := by
  have up := p.pos (zero_lt_one.trans_le one)
  have q := g.right
  refine ⟨⟨g.left.trans_le (le_max_left ..),add_pos q up,?_,(add_le_add_right p.hi _).trans t⟩,pd,ds⟩
  rw [smallSide,otherSide]
  exact max_le (g.le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right up.le)
    (by linarith))) (mul_le_mul (by linarith) (le_add_of_nonneg_left q.le) up.le (by linarith))

def paidAt (h : Layout D I) (u v : V) (len : 2 ≤ D.dist u v)
    (B : Coarse.Kit) (L : RoughSpatialField) (C R N H W F Y U : ℝ)
    (j : Bin N × PairBin N) (y : Config I) (t : ℝ) :=
  let d := bin N j.1
  if Bins N C U j.2 d then
    ENNReal.ofReal (charge H W F Y U d) *
      h.probe u v len B L C R (d/2) (smallSide N U d j.2) (otherSide N U j.2) y t
  else 0

lemma paidAt_m (j : Bin N × PairBin N) :
    Measurable (uncurry (h.paidAt u v len B L C R N H W F₁ Y U j)) := by
  unfold uncurry paidAt
  dsimp only
  split_ifs
  · exact measurable_const.mul h.probe_m
  exact measurable_const

def costAt (h : Layout D I) (u v : V) (len : 2 ≤ D.dist u v)
    (B : Coarse.Kit) (L : RoughSpatialField) (C R N H W F Y U : ℝ)
    (j : Bin N × PairBin N) (y : Config I) :=
  ∫⁻ t, h.paidAt u v len B L C R N H W F Y U j y t

lemma costAt_m (j : Bin N × PairBin N) :
    Measurable (h.costAt u v len B L C R N H W F₁ Y U j) :=
  (paidAt_m j).lintegral_prod_right'

lemma costAt_eq (j : Bin N × PairBin N) (z : Bins N C U j.2 (bin N j.1)) :
    h.costAt u v len B L C R N H W F₁ Y U j y₀ =
      ENNReal.ofReal (charge H W F₁ Y U (bin N j.1)) *
        h.cost u v len B L C R (bin N j.1 / 2) (smallSide N U (bin N j.1) j.2)
          (otherSide N U j.2) y₀ := by
  simp only [costAt,cost,paidAt,ite_eq_left z]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
end Layout

end
end NewtonI.Spread
