import CoulombR3.Section3.JoinedRead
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

abbrev leftType {I : Type} [Fintype I] (i : I) : Fintype (Others i) := inferInstance

attribute [local instance high] leftType

def taxes (h : Mount a) (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ)
    (j : Others h.slot) := tax a B U A j.val

include wt in
lemma witness_at (j : Others h.slot) :
    h.compare B U L mode y₁ (h.old j.val) (y₁.2.2 j).1 -
      h.compare B U L mode y₁ (h.before (h.old j.val)) (y₁.2.2 j).1 = (y₁.2.2 j).2 := by
  let x := Anchor.follow B n (sourceCap B r U) (h.launch mode y₁) y₁.2.1
  have d := h.reads j.property B L x (h.bundle y₁)
  rw [Frame.bundle,merge_other h.slot _ _ j] at d
  exact d

include env l₀ rel ch wt num panel att only in
lemma high_tree (nz : deposit (taxes h B U A) y₁.2.2 ≠ 0) :
    TreeReport (ch.extra.leftSlots h.toFrame) P A B (h.compare B U L mode y₁)
      (taxes h B U A) y₁.2.2 := by
  intro j
  have eq := wt.others j
  have m : (y₁.2.2 j).1 ∈ Icc (-B.Tbar) P.t₁ := by
    rw [eq]
    exact (l₀.realizes env.compat).clock j.val.val
  have p := deposit_ne nz j
  rw [taxes,eq] at p
  have u := installed env.compat env.sample env.control l₀ rel j.val
    (h.untagged num env.compat panel l₀ att only _ j.property) p
  refine ⟨m,h.old j.val,h.before (h.old j.val),rfl,?_⟩
  have a₁ : code a (h.old j.val) = (a.turn.child j.val.val).val :=
    congrArg Subtype.val (h.old_child _)
  have a₂ : code a (h.before (h.old j.val)) = (a.turn.father j.val.val).val :=
    congrArg Subtype.val (h.old_father _)
  rw [witness_at wt j,a₁,a₂,taxes,eq]
  exact u

end Paper

end
end CoulombR3.Section3.TwoChords
