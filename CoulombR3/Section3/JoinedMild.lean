import CoulombR3.Section3.JoinedPowers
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

def stock (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (l n : ℕ) :=
  trunk r B A n ^ l * trunk r B A n ^ 2 * grids n l

def smallLow (r : Coordinates.Range) (B : ExtendedBackground)
    (L : RoughSpatialField) (A C : ℝ) (l n : ℕ) :=
  choices l * tollLow r B L C l * stock r B A l n

def smallHigh (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM A C : ℝ) (l n : ℕ) :=
  tollHigh B C l * Mount.toll r B U bM A l n * stock r B A l n

open Mild in
lemma stock_mild (r : Coordinates.Range) (B : ExtendedBackground) (l : ℕ)
    (ap : 0 < A) : Mild (stock r B A l) := by
  have u : 0 < markFee B.T B.Tbar (sizeR r B) A :=
    markFee_pos B.hT B.hTbar (zero_lt_one.trans_le (size_one r B)) ap
  have e : Mild (trunk r B A) :=
    (real 1).plus ((real _).times Mild.log (Eventually.of_forall fun _ => u.le))
  exact ((e.pow l).mul (e.pow 2)).mul ((bins.pow 2).pow (l^2))

lemma low_mild (r : Coordinates.Range) (B : ExtendedBackground) (L : RoughSpatialField)
    (C : ℝ) (l : ℕ) (ap : 0 < A) : Mild (smallLow r B L A C l) := by
  have f : choices l * tollLow r B L C l ≠ ⊤ := by
    unfold choices tollLow
    have := Model.lowConst_fin B L C (Spread.reach r B l) l
    finiteness
  exact (Mild.const f).mul (stock_mild r B l ap)

lemma high_mild (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM C : ℝ) (l : ℕ) (ap : 0 < A) : Mild (smallHigh r B U bM A C l) := by
  have f : tollHigh B C l ≠ ⊤ := by unfold tollHigh;finiteness
  exact ((Mild.const f).mul (Mount.rate_mild r B U bM A l)).mul (stock_mild r B l ap)

def credit (r : Coordinates.Range) (direct : Bool) :=
  Specification.debt r - mu₀ - premium direct

include fl in
lemma actual_low (L : RoughSpatialField) (A a₁ : ℝ) (l : ℕ) :
    power n (Specification.debt r) * billLow low A L l (lagCut r a₁ n) =
      smallLow r B L A C l n *
        power n (Specification.debt r-1+8*r.α-1/6+30*mu₀+2*a₁) := by
  have p := zero_lt_one.trans_le low.pn
  rw [billLow,lemma_3_29_intlow fl]
  unfold smallLow stock factor cost
  have h : Specification.debt r-1+8*r.α-1/6+30*mu₀+2*a₁ =
      Specification.debt r + exponent r mu₀ * ((2:ℕ):ℝ) + (1/3+(1/2+5*mu₀)+(mu₀+2*a₁)) :=
    by unfold exponent;push_cast;ring
  rw [h,power_plus p _ (1/3+(1/2+5*mu₀)+(mu₀+2*a₁)),power_plus p (Specification.debt r),
    power_times,mul_pow]
  ring

include fh qp in
lemma actual_high (U : Pins.Calibration) (bM A : ℝ) (l : ℕ) (mode : Bool) :
    power n (credit r high.direct) *
        Mount.invoice r B U bM A l n mode Q (billHigh high A l) =
    smallHigh r B U bM A C l n *
        power n (Specification.debt r-1+8*r.α+34*mu₁-mu₀+Mount.loss r mode) := by
  have p := zero_lt_one.trans_le high.pn
  have e := lemma_3_30_inthigh qp fh l
  have h : Specification.debt r-1+8*r.α+34*mu₁-mu₀+Mount.loss r mode =
      (credit r high.direct + Mount.loss r mode) + exponent r mu₁ * ((2:ℕ):ℝ) +
      (premium high.direct + (1/2+5*mu₁)*2) := by
    unfold exponent credit;push_cast;ring
  unfold smallHigh stock Mount.invoice billHigh factor cost
  rw [h,power_plus p _ (premium high.direct + (1/2+5*mu₁)*2),
    power_plus p _ (exponent r mu₁ * ((2:ℕ):ℝ)),power_plus p (credit r high.direct),
    power_times,mul_pow]
  conv_rhs => rw [show ∀ (a b c d e f g : ℝ≥0∞), a*b*c*(d*e*f*g) = (a*g)*(b*c*d*e*f) by
    intros;ac_rfl, ← e]
  ring

end Paper

end
end CoulombR3.Section3.TwoChords
