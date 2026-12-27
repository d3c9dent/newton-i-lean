import NewtonI.Joined.Install

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.TwoChords.Paper
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}
open CoulombR3.Section3.TwoChords.CoreGraph
open CoulombR3.Section3.TwoChords.Paper (Choices Channels ticks Slots marginal projection deposit excess deposit_ne two_prod)
open NewtonI.Spread (timeCharge timeCharge_m conditional Short)
variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : Physical.Edge A.n}
  {T : Set (Pins.Times A.n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}


open NewtonI.Anchor (Frame)
open NewtonI.Spread (Layout)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
open CoulombR3.Section3.TwoChords.Paper (Extra ends raised sub_raised clocks clocks_m)
variable {f : Fin 2 → V × V} {i₀ : Fin 2} {g : Frame D I}
    {Y₀ : V → ℝ → PhasePoint} {x₀ y₀ : V} {S₂ : Finset V}
    {h₂ : Slots G (I ⊕ Fin 2)}

open NewtonI.Timing
open NewtonI.Seed (Pass Guard subgraph Picture Badge Bid Timer)
open NewtonI.Anchor (Mount wallet mu₀ iota)
open NewtonI.Spread (Exposure edge_time Support_of_hit)
open NewtonI.Tree (PriceData priceData)
open scoped Sym2
variable {p₂ : I → RoughPin} {Y₂ : a.J.verts → ℝ → PhasePoint}
  {G₁ : SimpleGraph a.J.verts} {S₁ : Finset a.J.verts} {h : Mount a}
  {s₂ : Slots G₁ (I ⊕ Fin 2)} {F : PriceData}
  {L₁ : Level A.n (zoom F) μ C} {apex : Option (Physical.Edge A.n)}
  {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {a' b' : ℝ} [Short B]

variable (env : Setting a P ch C₀ F B μ C apex)
    (chan : Channels a w₂)

open NewtonI.Tree (capD)
open NewtonI.Seed (fees tags)
open CoulombR3.Section3.TwoChords.Paper (excess_le excess_mul)
variable {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₃ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {P' : Trial A} {C₁ : ℝ}
  {j₁ : Core t₁.q t₁.J} {h₁ : Mount t₁} {y₁ : Input h₁.slot} {mode fixed : Bool}
  (pic : Picture P ch Mp C₀ C₁ a₀ t₁ m₀ r₁ tm z₃)

open NewtonI.Coordinates
open NewtonI.Seed (rate_band pair_tagged)
variable {w₃ : Choices t₁} (cx : Channels t₁ w₃)
    (env₁ : Setting t₁ P ch C₀ F B μ C apex)

lemma read_free (u : NewtonI.Spread.Layout D I) (y : Config I) (i : I) (m : (y.1 i).1 ∈ B.interval) :
    let z := natural B L (u.initial B L y)
    let x := (u.index i).val
    let p := stem u.tree u.root u.root x
    z x (y.1 i).1 - z p (y.1 i).1 = (y.1 i).2 := by
  have k := u.at_pin (t:=clocks y.1) (L:=L) i m (fun i => (y.1 i).2,y.2)
  rw [NewtonI.Spread.Layout.readout,NewtonI.Spread.phases_at,NewtonI.Lag.diff,u.at_index] at k
  exact k

abbrev trunkLayout (a : Route r H) := NewtonI.Spread.actualLayout (Seat.zero a)
abbrev plain (a : Route r H) (B : Coarse.Kit) (L : RoughSpatialField)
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

include env₁ pic cx in
lemma low_tree (c : Speed.Clear t₁) (L : RoughSpatialField)
    (nz : deposit (tax t₁ F) (focus t₁.J z₃).1 ≠ 0) :
    TreeReport (slots cx.extra (trunkLayout t₁)) P F B
      (plain t₁ B L (focus t₁.J z₃)) (tax t₁ F) (focus t₁.J z₃).1 := by
  intro j
  let y := focus t₁.J z₃
  have m := clocks_on pic env₁ j.val
  have u := installed pic env₁ j (c j) (deposit_ne nz j)
  have r := read_free (L:=L) (trunkLayout t₁) y j m.2
  have w := local_ends t₁ j
  let f := trunkLayout t₁
  let x := (f.index j).val
  refine ⟨m.1,x,stem f.tree f.root f.root x,rfl,?_⟩
  rw [← w.1,← w.2,show (z₃.1 j.val).2 = (y.1 j).2 from rfl,← r] at u
  exact u


end
end NewtonI.TwoChords.Paper
