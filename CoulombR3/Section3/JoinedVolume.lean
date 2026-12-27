import CoulombR3.Section3.JoinedCount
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

def billLow (low : Level n (Paper.limit r B) mu₀ C)
    (A : ℝ) (L : RoughSpatialField) (l : ℕ) (gap : ℝ) :=
  choices l * (factor r B A mu₀ n l *
    (grids n l * low.lowCap B L (Spread.reach r B l) gap l))

def billHigh (high : Level n (Paper.limit r B) mu₁ C) (A : ℝ) (l : ℕ) :=
  factor r B A mu₁ n l * (grids n l * high.highCap B l)


include s₀ card ch pd in
lemma single_lower (data : RoughFieldData B.Tbar B.T) :
    integrate (pinLaw (tax a B U A)) (ch.chargeLow low U A data.field l gap) ≤
      factor r B A mu₀ n l * (grids n l * low.lowCap B data.field (Spread.reach r B l) gap l) := by
  have e := ch.extra.twice (trunkLayout a)
  obtain ⟨x,c,cy,g⟩ := ch.extra.loop a.twigs 0
  have j : picked a w₂ = c.edges.toFinset := by
    rw [picked,g]
    ext z; simp
  have rn : 0 ≤ Spread.reach r B l := by
    unfold Spread.reach; linarith [budget_low r B l,size_one r B]
  rw [Channels.chargeLow,j]
  refine (lower_cost _ _ (fun _ => tax_m _) (fun _ => tax_fin _) e cy card data rn pd).trans ?_
  exact mul_le_mul' (factor_le (trees card) s₀.paid) (mul_le_mul' (card_grid n card) le_rfl)

include s₀ card pd in
theorem lower_total (data : RoughFieldData B.Tbar B.T) :
    (∫⁻ y, sumLow a low U A data.field l gap y ∂(Seat.zero a).pins B U A) ≤
      billLow low A data.field l gap := by
  unfold sumLow
  rw [lintegral_finsetSum _ (fun w _ => w.property.m_low)]
  refine (Finset.sum_le_sum (fun w _ => single_lower s₀ (U:=U) (low:=low) w.property card pd data)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul' (card_pairs card) le_rfl

include s₀ card ch in
lemma upper_total (h : Mount a) (data : RoughFieldData B.Tbar B.T) :
    h.costed B U A (billHigh high A l) (ch.chargeHigh h high U A data.field h.mark) := by
  intro j x
  have rgt := ch.extra.ground h.toFrame
  have k : (sites h.toFrame).card ≤ l := (sites_card _).le.trans (stems card h)
  change (∫⁻ p, ch.chargeHigh h high U A data.field h.mark (j,x,p)
    ∂Measure.pi (pinLaw (taxes h B U A))) ≤ _
  refine (upper_cost h.toFrame (ch.markSlots h)
    (ρ₁:=taxes h B U A) (fun _ => tax_m _) (fun _ => tax_fin _) rgt (fixed_two _ _) k data j x).trans ?_
  exact mul_le_mul' (factor_le (stems card h) s₀.paid) (mul_le_mul' (card_grid n card) le_rfl)

end Paper

end
end CoulombR3.Section3.TwoChords
