import CoulombR3.Section3.SpreadMargins
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume Lag
variable {B : ExtendedBackground} {L : RoughSpatialField} {C R D₁ a b : ℝ}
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

variable {t₀ : Sym2 V → ℝ} {J₂ p₁ q₁ : ℝ}


structure Scaled (N W H F Y U J : ℝ) : Prop where
  large : 3 ≤ N
  radius : 1 ≤ W
  high : 1 ≤ H
  count : 1 ≤ F
  sum : F ≤ N
  loss : 1 ≤ Y
  small : Y ≤ N
  know : Risk N U
  near : 0 ≤ J

lemma delivery (o : Sample N c W T r A) (b₁ : Scaled N W H F₁ Y U J₂)
    (g : Gates B L C (coverSize W J₂) W)
    (y : h.initial B L y₀ ∈ boxPhase R V)
    (e : ∀ i, (y₀.1 i).1 = t₀ (h.edge i)) (l : ∀ i, (y₀.1 i).1 ∈ Kick.span B)
    (a₁ : t₀ s(u,v) ∈ Kick.span B) (len : 2 ≤ D.dist u v)
    (mp : 0 < m) (mx : m ≤ N) (mg : Y⁻¹ ≤ F₁*width h.tree t₀ s(u,v)*m)
    (point : Point N W H p₁ q₁ (t₀ s(u,v),z) price)
    (cl : h.Close u v B L J₂ U (width h.tree t₀ s(u,v)) y₀ (t₀ s(u,v)) z) :
    ENNReal.ofReal (m⁻¹*N⁻¹)*price ≤
      h.bill B L C R N H W (2*F₁) Y U y₀ (u,v) (t₀ s(u,v)) ∨
    1 ≤ ∫⁻ t, h.bill B L C R N H W (2*F₁) Y U y₀ (u,v) t := by
  have yp := zero_lt_one.trans_le b₁.loss
  have fp := zero_lt_one.trans_le b₁.count
  have b := sufficient_width o.big mp yp fp mx b₁.small b₁.sum mg (width_small e l a₁)
  obtain ⟨j,j₁,j₂⟩ := locate o.one b
  obtain ⟨i,r₀,r₁,r₂,r₃,r₄⟩ := point.choose o.one o.rad g.size
  have act := interval len e l a₁ j₁ j₂
  have mt := cl.fit b₁.near point o.rad j₂ (b₁.know.pos o.pn) r₀ r₂ r₄
  have m : h.Hit u v len B L (coverSize W J₂) R (bin N j)
      (smallSide N U (bin N j) i) (otherSide N U i) y₀ (t₀ s(u,v)) := ⟨act,y,mt⟩
  have v₁ : price ≤ ENNReal.ofReal (H/(px i^3*qx i)) := by
    have e₁ := r₀.left
    have e₂ := r₀.right
    have e₃ := e₁.trans_le r₁
    have ep := b₁.high
    refine point.bound.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  rcases spreadone o g b₁.know b₁.loss (by linarith [b₁.count] : 1 ≤ 2*F₁) b₁.high mp (j,i) r₀
    (r₃.trans point.cap) (point.low.trans r₄) (weight_inverse mp yp fp mg j₂) v₁ m with s|s
  · exact .inl (s.trans (bill_at len (j,i) _))
  exact .inr (s.trans (lintegral_mono (bill_at len (j,i))))
end Layout

end
end CoulombR3.Section3.Spread
