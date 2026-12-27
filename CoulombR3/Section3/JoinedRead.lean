import CoulombR3.Section3.JoinedBoth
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

lemma read_free (u : Layout D I) (y : Config I) (i : I) (m : (y.1 i).1 ∈ Kick.span B) :
    let z := natural B L (u.initial B L y)
    let x := (u.index i).val
    let p := stem u.tree u.root u.root x
    z x (y.1 i).1 - z p (y.1 i).1 = (y.1 i).2 := by
  have k := u.at_pin (t:=clocks y.1) (L:=L) i m (fun i => (y.1 i).2,y.2)
  rw [Layout.readout,phases_at,Lag.diff,u.at_index] at k
  exact k

abbrev trunkLayout (a : Route r H) := actualLayout (Seat.zero a)
abbrev plain (a : Route r H) (B : ExtendedBackground) (L : RoughSpatialField)
    (y : Config (Core a.q a.J)) := natural B L ((trunkLayout a).initial B L y)

lemma local_ends (a : Route r H) (j : Core a.q a.J) :
    let u := trunkLayout a
    let x := (u.index j).val
    let p := stem u.tree u.root u.root x
    code a x = (a.turn.child j.val).val ∧ code a p = (a.turn.father j.val).val := by
  let y := (VelocityTest.place a j).val
  have g := far_pos a.twigs (VelocityTest.place a j).property
  obtain ⟨i,e,f⟩ := points a y g
  have b : i = j := (VelocityTest.place a).injective (Subtype.ext (Subtype.ext e))
  subst i
  change _ ∧ (stem a.twigs a.entry a.entry y).val.val = _
  rw [first_stem g,← f]
  exact ⟨rfl,rfl⟩

include env l₀ rel ch in
lemma low_tree (c : clear a) (L : RoughSpatialField)
    (nz : deposit (tax a B U A) (record a (project a.q t₀) z₂).1 ≠ 0) :
    TreeReport (ch.extra.slots (trunkLayout a)) P A B
      (plain a B L (record a (project a.q t₀) z₂)) (tax a B U A) (record a (project a.q t₀) z₂).1 := by
  intro j
  let y := record a (project a.q t₀) z₂
  have m : (y.1 j).1 ∈ Icc (-B.Tbar) P.t₁ := (l₀.realizes env.compat).clock j.val
  have u := installed env.compat env.sample env.control l₀ rel j (c j) (deposit_ne nz j)
  have r := read_free (L:=L) (trunkLayout a) y j (Icc_subset_Icc_right env.endpoint m)
  have w := local_ends a j
  let f := trunkLayout a
  let x := (f.index j).val
  refine ⟨m,x,stem f.tree f.root f.root x,rfl,?_⟩
  rw [← w.1,← w.2,show z₂.1 j.val = (y.1 j).2 from rfl,← r] at u
  exact u

end Paper

end
end CoulombR3.Section3.TwoChords
