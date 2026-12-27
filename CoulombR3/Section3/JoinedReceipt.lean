import CoulombR3.Section3.JoinedHigh
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment
open Spread VelocityTest Anchor Reduction Coordinates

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

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ}


open Residence
namespace Paper

variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : LocalEdge P}
  {T : Set (Pins.Times n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}

open CoreGraph
variable {f : Fin 2 → V × V} {i₀ : Fin 2} {g : Frame D I}
    {Y₀ : V → ℝ → PhasePoint} {x₀ y₀ : V} {S : Finset V}
    {h₂ : Slots G (I ⊕ Fin 2)}


variable (rk : 2 ≤ graphNullity (a.J.map H.hom).coe)

variable {I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {a₁ b₁ : ℝ}
    {apex : Option (LocalEdge P)} {M₁ : ℝ}
    {L₁ : Level n (Paper.limit r B) μ C}
    {Y₂ : a.J.verts → ℝ → PhasePoint} {G₁ : SimpleGraph a.J.verts}
    {S₁ : Finset a.J.verts} {h : Mount a}
    {j₁ : Core a.q a.J}
    (occ : Occurrence r B A b₀ η a₁ b₁ k hn hc I₀ (a.J.map H.hom) S₀)
    (l₀ : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)

variable (env : Setting a B U A ε D₀ Z b₀ μ C k hn hc apex)
    (ch : Channels a w₂)
    {s₂ : Slots G₁ (I ⊕ Fin 2)}
    {p₂ : I → RoughPin}
    {Y₃ : a.J.verts → ℝ → PhasePoint}

variable {y₁ : Input h.slot} {mode : Bool} {Q₀ : ℝ}
    (wt : h.Witness B U L bM l P mode (record a (project a.q t₀) z₂).1 y₁)
    (att : h.Attached e)
    (only : Only B A hn hc (a.J.map H.hom) e)
    (num : Numbers r θ η)
    (panel : Panel r B U bM ε d Z D₀ A M₁ k b n data)

attribute [local instance high] leftType

variable (cell : Margin r B U bM θ l n)
    (ok : VelocityTest.Scale r B A P) (card : Fintype.card a.J.verts ≤ l)
    (cl : clear a) (small : SmallEdges B A mu₀ hn hc (a.J.map H.hom))
    (base₀ : Setting a B U A ε D₀ Z b₀ mu₀ C k hn hc none)
    (base₁ : Setting a B U A ε D₀ Z b₀ mu₁ C k hn hc (some e))
    {low : Level n (Paper.limit r B) mu₀ C}
    {high : Level n (Paper.limit r B) mu₁ C}

variable (lf : C*(n:ℝ)^(1/3:ℝ) ≤ low.fixed)
  (hf : C/Q ≤ high.fixed) (qp : 0 < Q) (up : e.initialScale ≤ Q) (dw : Q ≤ 2*e.initialScale)
  (rule : high.direct = true → FirstRange B A e)
  {gap : ℝ}

variable (wit : h.Witness B U data.field bM l P mode (record a (project a.q t₀) z₂).1 y₁)

namespace Channels

def chargeLow (ch : Channels a w₂) (low : Level n (Paper.limit r B) mu₀ C)
    (U : Pins.Calibration) (A : ℝ) (L : RoughSpatialField) (l : ℕ) (gap : ℝ) :=
  lower (trunkLayout a) ch.allSlots low (picked a w₂) B L (Spread.reach r B l) gap
    (tax a B U A) (factor r B A mu₀ n (Fintype.card (Core a.q a.J)))

def chargeHigh (ch : Channels a w₂) (h : Mount a) (high : Level n (Paper.limit r B) mu₁ C)
    (U : Pins.Calibration) (A : ℝ) (L : RoughSpatialField) (mode : Bool) :=
  upper h.toFrame (ch.markSlots h) high r B U L mode (taxes h B U A)
    (factor r B A mu₁ n (Fintype.card (Others h.slot)))

lemma m_low (ch : Channels a w₂) : Measurable (ch.chargeLow low U A L l gap) :=
  lower_m _ _ (fun _ => tax_m _)

lemma m_high (ch : Channels a w₂) : Measurable (ch.chargeHigh h high U A L mode) :=
  upper_m _ _ (fun _ => tax_m _)

end Channels

include base₀ l₀ rel cl small num occ ok card panel cell ch lf in
theorem low_receipt
    (pay : ∀ t ∈ T, project a.q t = project a.q t₀ →
      (Seat.zero a).Lives B U bM d Z A k b hn hc t ∧ gap ≤ spread a t (w₂ 0)) :
    omittedIntegral a.q (FirstEquality.clocks B A hn hc) T (project a.q t₀) ≤
      ch.chargeLow low U A data.field l gap (record a (project a.q t₀) z₂) := by
  have m : inSpan B (clocks (record a (project a.q t₀) z₂).1) :=
    fun j => Icc_subset_Icc_right base₀.endpoint ((l₀.realizes base₀.compat).clock j.val)
  rw [Channels.chargeLow,lower,wholeTest,ite_eq_left m]
  refine two_times base₀.compat base₀.sample.pay ch
    (ch.lowTerm_m (record a (project a.q t₀) z₂))
    (ENNReal.prod_ne_top (fun _ _ => tax_fin _ _)) ?_
  intro nz t ht eq nj
  obtain ⟨live,g⟩ := pay t ht eq
  rw [←eq] at nz rel ⊢
  exact low_point occ live rel ch num panel cell ok card cl small base₀ lf g nz nj

include base₁ rel att only num panel cell ch hf qp up dw rule wit in
theorem high_receipt
    (pay : ∀ t ∈ T, project a.q t = project a.q t₀ →
      (Seat.zero a).Lives B U bM d Z A k b hn hc t) :
    omittedIntegral a.q (FirstEquality.clocks B A hn hc) T (project a.q t₀) ≤
      ch.chargeHigh h high U A data.field mode y₁ := by
  refine two_times base₁.compat base₁.sample.pay ch
    (ch.highTerm_m (h:=h) (high:=high) (U:=U) (L:=data.field) (mode:=mode) y₁)
    (β:=deposit (taxes h B U A) y₁.2.2)
    (ENNReal.prod_ne_top (fun _ _ => tax_fin _ _)) ?_
  intro nz t ht eq nj
  have live := pay t ht eq
  rw [←eq] at wit rel
  exact high_point live rel ch att only num panel cell base₁ hf qp up dw rule wit nz nj

end Paper

end
end CoulombR3.Section3.TwoChords
