import CoulombR3.Section3.JoinedTwoint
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

variable {req : Pins.Request n} {price : ℝ≥0∞}
    (cap : ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤ price)
    (run₁ : Equipped r B U bM ε d Z D₀ A b₀ η θ M₁ k b n K data)
    (legal : a.Legal B U A k b hn hc req)
    (given : name e ∈ req.prescribed) (li : Licensed r U P B A)
    (fund : Frame.Funds r B U bM l n) (bm : 0 ≤ bM)

variable (pd : 0 < gap) (law : UniformFees r B U A n)
    (sq : (n:ℝ)^(-(1/3:ℝ)) ≤ Q)

variable (pn : 1 ≤ (n:ℝ)) (ap : 0 < A) (cp : 0 ≤ C)
    (ul : a₁ ≤ r.α)
    (fl : low.fixed = C*(n:ℝ)^(1/3:ℝ)) (fh : high.fixed = C/Q)

def tollLow (r : Coordinates.Range) (B : ExtendedBackground)
    (L : RoughSpatialField) (C : ℝ) (l : ℕ) :=
  16 * Model.lowConst B L C (Spread.reach r B l) l *
    ENNReal.ofReal C * ENNReal.ofReal (trials r)

def tollHigh (B : ExtendedBackground) (C : ℝ) (l : ℕ) :=
  4 * ENNReal.ofReal (Model.price B C)^l * ENNReal.ofReal C * ENNReal.ofReal C ^ 2

def premium (direct : Bool) : ℝ := if direct then 0 else 1/3

lemma fee_exact (p : 1 ≤ (n:ℝ)) (w : 0 ≤ W) :
    ENNReal.ofReal (W / thin μ n) = ENNReal.ofReal W * power n (1/2+5*μ) := by
  have t := zero_lt_one.trans_le p
  rw [Residence.thin,div_eq_mul_inv,ENNReal.ofReal_mul w,←Real.rpow_neg t.le]
  rw [show -(-(1/2:ℝ)-5*μ) = 1/2+5*μ by ring]
  rfl

lemma reverse_gap (r : Coordinates.Range) (a₁ : ℝ) (p : 1 ≤ (n:ℝ)) :
    ENNReal.ofReal (lagCut r a₁ n)⁻¹ =
      ENNReal.ofReal (trials r) * power n (mu₀+2*a₁) := by
  have t := zero_lt_one.trans_le p
  have u : 0 ≤ trials r := by unfold trials;positivity
  rw [lagCut,inv_div,div_eq_mul_inv,ENNReal.ofReal_mul u,←Real.rpow_neg t.le]
  rw [show -(-mu₀-2*a₁) = mu₀+2*a₁ by ring]
  rfl

include fl in
theorem lemma_3_29_intlow (L : RoughSpatialField) (a₁ : ℝ) (l : ℕ) :
    low.lowCap B L (Spread.reach r B l) (lagCut r a₁ n) l =
    tollLow r B L C l * power n (1/3+(1/2+5*mu₀)+(mu₀+2*a₁)) := by
  have c : 0 ≤ C := by linarith [low.large]
  have p := zero_lt_one.trans_le low.pn
  rw [Level.lowCap,Level.fixedFee,fl,fee_exact low.pn (mul_nonneg c (by positivity)),
    ENNReal.ofReal_mul c,reverse_gap r a₁ low.pn,power_plus p _ (mu₀+2*a₁),
    power_plus p (1/3) (1/2+5*mu₀)]
  unfold tollLow FirstEquality.power
  ac_rfl

include fh qp in
theorem lemma_3_30_inthigh (l : ℕ) :
    ENNReal.ofReal Q ^ 2 * high.highCap B l =
    tollHigh B C l * power n (premium high.direct + (1/2+5*mu₁)*2) := by
  have c : 0 ≤ C := by linarith [high.large]
  have p := zero_lt_one.trans_le high.pn
  have loss : ENNReal.ofReal high.loss = ENNReal.ofReal C * power n (premium high.direct) := by
    unfold Level.loss premium
    split
    · simp [FirstEquality.power]
    · exact ENNReal.ofReal_mul c
  have cancel : ENNReal.ofReal Q * ENNReal.ofReal (C / Q) = ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_mul qp.le,mul_div_cancel₀ _ qp.ne']
  have two := power_times n (1/2+5*mu₁) 2
  push_cast at two
  rw [Level.highCap,loss,Level.fixedFee,fh,fee_exact high.pn (div_nonneg c qp.le),
    power_plus p (premium high.direct),two]
  unfold tollHigh
  rw [show ENNReal.ofReal C ^ 2 = (ENNReal.ofReal Q * ENNReal.ofReal (C/Q))^2 by rw [cancel] ]
  ring

end Paper

end
end CoulombR3.Section3.TwoChords
