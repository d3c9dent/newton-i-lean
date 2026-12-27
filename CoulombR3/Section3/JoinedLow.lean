import CoulombR3.Section3.JoinedMotion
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

abbrev Channels.allSlots (ch : Channels a w₂) := ch.extra.slots (trunkLayout a)
abbrev Channels.markSlots (ch : Channels a w₂) (h : Mount a) := ch.extra.leftSlots h.toFrame
abbrev picked (a : Route r H) (w₂ : Choices a) := ringOf a.twigs (ends w₂ 0)
abbrev retained (a : Route r H) (w₂ : Choices a) := raised (twig a.q a.J) w₂

def Channels.lowTerm (ch : Channels a w₂) (low : Level n (Paper.limit r B) mu₀ C)
    (L : RoughSpatialField) (l : ℕ) (gap : ℝ) (y : Config (Core a.q a.J)) (u : Fin 2 → ℝ) :=
  low.lowPoint (retained a w₂) (picked a w₂) B L (Spread.reach r B l) gap
    ((trunkLayout a).initial B L y) (ch.allSlots.allTimes (clocks y.1) u)

lemma Channels.lowTerm_m (ch : Channels a w₂) (y : Config (Core a.q a.J)) :
    Measurable (ch.lowTerm low L l gap y) := by
  exact low_borel measurable_const
    (ch.allSlots.allTimes_m.comp (measurable_const.prodMk measurable_id))

include base₀ l₀ rel cl small num occ ok card panel cell ch lf in
theorem low_point
    (lag : gap ≤ spread a t₀ (w₂ 0))
    (nz : deposit (tax a B U A) (record a (project a.q t₀) z₂).1 ≠ 0)
    (z : joint a B A hn hc w₂ (ticks a w₂ t₀) ≠ 0) :
    deposit (tax a B U A) (record a (project a.q t₀) z₂).1 *
      joint a B A hn hc w₂ (ticks a w₂ t₀) ≤
    factor r B A mu₀ n (Fintype.card (Core a.q a.J)) *
      ch.lowTerm low data.field l gap (record a (project a.q t₀) z₂) (ticks a w₂ t₀) := by
  obtain ⟨y,e⟩ := low_motion occ l₀ rel num panel cell ok card cl small base₀
  have rgt := basic_graph (G₁:=retained a w₂) (S₁:=Finset.univ) (L₁:=low) base₀ y
  have tr := low_tree l₀ rel base₀ ch cl data.field nz
  have m := both base₀ ch rgt (fun _ => rfl) tr z
  have b := ch.allSlots.wide (τ:=localTime a t₀)
    (t:=clocks (record a (project a.q t₀) z₂).1) (z:=ticks a w₂ t₀)
    (ch.extra.loop a.twigs 0) (time_local (Seat.zero a)) (fun _ => rfl) lag
  exact two_prod (m.low rgt lf base₀.endpoint b e)

end Paper

end
end CoulombR3.Section3.TwoChords
