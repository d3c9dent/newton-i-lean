import CoulombR3.Section3.JoinedCapture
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

def grids (n l : ℕ) : ℝ≥0∞ := ((Spread.count n : ℝ≥0∞)^2) ^ (l^2)
def choices (l : ℕ) : ℝ≥0∞ := ((l : ℝ≥0∞)*l)^2

lemma card_grid (n : ℕ) (small : Fintype.card V ≤ l) :
    (Fintype.card (Grid n V) : ℝ≥0∞) ≤ grids n l := by
  have d : Fintype.card (Sym2 V) ≤ l^2 := by
    refine (Fintype.card_le_of_surjective (uncurry Sym2.mk) Sym2.mk_surjective).trans ?_
    rw [Fintype.card_prod,pow_two]
    exact Nat.mul_le_mul small small
  have j : 1 ≤ (Spread.count n : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ Spread.count n by unfold Spread.count;omega)
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_mul,←pow_two]
  exact pow_le_pow_right₀ (one_le_pow₀ j) d

include card in
lemma card_pairs : (Fintype.card (LegalPair a) : ℝ≥0∞) ≤ choices l := by
  have p := Fintype.card_subtype_le (Channels a)
  unfold Choices at p
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] at p
  unfold choices
  exact_mod_cast p.trans (Nat.pow_le_pow_left (Nat.mul_le_mul card card) 2)

include card in
lemma trees : Fintype.card (Core a.q a.J) ≤ l := by
  have e := a.twigs.card_edgeFinset
  rw [(limbs (trunkLayout a)).card] at e
  omega

include card in
lemma stems (h : Mount a) : Fintype.card (Others h.slot) ≤ l :=
  (Fintype.card_subtype_le (fun j => ¬j = h.slot)).trans (trees card)

lemma factor_le (h : i ≤ l) (j : 1 ≤ freight r B A n) :
    factor r B A μ n i ≤ factor r B A μ n l :=
  mul_le_mul' (pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr j) h) le_rfl

end Paper

end
end CoulombR3.Section3.TwoChords
