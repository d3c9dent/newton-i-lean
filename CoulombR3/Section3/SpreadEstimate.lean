import CoulombR3.Section3.SpreadPrecision
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {a₁ b₁ x₁ F : ℝ}

variable (num : Numbers r θ η) (pn : 1 ≤ (n:ℝ)) (hm : 0 ≤ M)
    (branch : insideCost a.q a.J = 0 ∨ mu₁ ≤ M)
    (ul : a₁ ≤ r.α) (al : 0 ≤ a₁)

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
  (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
  (rel : p₁.RelationAt P (project a.q t₀) z₂) (c : clear a)
  (panel : Panel r B U bM ε d Z D₀ A C k b n data)
  (bd : TreeVolume.Bounded r B A n)
  {I₀ : Full n} {k₀ : ℕ} (g : Grown r B A b₀ η k₀ (labels hn hc) I₀ (a.J.map H.hom))
  (ok : Scale r B A P) (me : η ≤ M)
  (e : SmallEdges B A M hn hc (a.J.map H.hom)) (small : Fintype.card a.J.verts ≤ l)

def Found (a : Route r H) (B : ExtendedBackground) (A a₁ F : ℝ) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (t : Pins.Times n) :=
  ∃ w, loose a w ∧ ((n:ℝ)^(2*a₁))⁻¹ ≤ F*spread a t w*Section3.total B A (labels hn hc) (side a w)

lemma a_slot (u : a₁ ≤ r.α) (p : Numbers r θ η) : 2*a₁ ≤ 1 := by
  linarith [p.funds.1,mu₁_small]

include num hm ul al
lemma scale_ready (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (l : ℕ) (fp : 1 ≤ F) (fl : F ≤ (n:ℝ)^θ) :
    Layout.Scaled n (sizeR r B) (freight r B A n) F ((n:ℝ)^(2*a₁))
      (tolerance n M θ) (precision r B l) := by
  refine ⟨s₀.big,s₀.rad,s₀.paid,fp,fl.trans ?_,Real.one_le_rpow s₀.one
    (by linarith),?_,risk s₀.one hm num.pos.le,precision_nn ..⟩
  · exact Real.rpow_le_self_of_one_le s₀.one (by linarith [num.funds.2.2,mu₁_small])
  exact Real.rpow_le_self_of_one_le s₀.one (a_slot ul num)

include vc l₀ rel c panel bd g ok me e small branch
lemma estimate (fp : 1 ≤ F) (fl : F ≤ (n:ℝ)^θ) (lm : M < 1)
    (found : Found a B A a₁ F hn hc t₀) :
    Billable p₁ B data.field A (reach r B l) F ((n:ℝ)^(2*a₁)) (tolerance n M θ)
      (precision r B l) hn hc t₀ z₂ := by
  have p : 1 ≤ (n:ℝ) := by linarith [panel.size]
  let W := budget r B l * tolerance n M θ
  have tol := risk p hm num.pos.le
  have tl := tol.pos (zero_lt_one.trans_le p)
  have bl := budget_low r B l
  have t : Tame p₁ P B data.field t₀ z₂ W := by
    intro y u hu
    rw [discrepancy,norm_sub_rev]
    exact (smooth_comparison l₀ vc rel panel g c ok hm me e small _ _ hu).trans
      (err_m num p branch B l)
  obtain ⟨w,u,m⟩ := found
  have s : side a w ∈ (a.J.map H.hom).edgeSet :=
    show (a.J.map H.hom).Adj (code a w.1) (code a w.2) from ⟨_,_,u.1,rfl,rfl⟩
  have d : 0 ≤ spread a t₀ w := width_nn ..
  have b : 2*tolerance n M θ ≤ W := mul_le_mul_of_nonneg_right bl tl.le
  have h : BridgeRoom a B A hn hc w (W*spread a t₀ w) := fun v =>
    (finance num p branch ul al fl (zero_le_one.trans fp) v d m).trans
      (mul_le_mul_of_nonneg_right b d)
  refine billable vc l₀ rel c panel.fld panel.pos u small (by linarith) t h bd ?_ ?_
    ((e _ s).trans (Real.rpow_le_self_of_one_le p lm.le)) m
  · exact add_le_add (mul_le_of_le_one_right (by linarith) tol.hi) le_rfl
  unfold precision W
  rw [mul_assoc]

end
end CoulombR3.Section3.Spread
