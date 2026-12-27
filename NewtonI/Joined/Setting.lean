import NewtonI.Joined.Ground
import NewtonI.MarkTest.Chord
import NewtonI.Spread.Scene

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

def Enough (P : Trial A) (bg : Physical.Background) (J : Full A.n) :=
  ∀ x ∈ J.edgeSet, P.N^(-(4*alpha bg)) ≤ P.eventW x

lemma enough (o : NewtonI.Spread.Scene P bg I₀ J₀ S₀ k a' b') :
    Enough P bg J₀ := by
  intro x m
  by_cases j : x ∈ I₀.edgeSet
  · have c : 1 ≤ k :=
      Nat.le_trans ((Set.ncard_pos (s:=I₀.edgeSet)).mpr ⟨x,j⟩) o.cy.size
    have u := o.cy.params.range
    have l := (le_mul_of_one_le_right u.1.le (show (1:ℝ) ≤ k by exact_mod_cast c)).trans u.2.2.2.2
    exact (Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [l,alpha_pos bg])).trans
      (o.cy.floor x j)
  exact (WindowTest.fresh P.one (seedEta_pos bg) (alpha_pos bg) o.init.1 o.gr.ended.1 x m j).1

structure Setting (a : Route r H) (P : Trial A) (ch : FixedChoice bg err h₀) (C₀ : ℝ)
    (F : PriceData) (B : Coarse.Kit) (μ C : ℝ) (o : Option (Physical.Edge A.n)) : Prop where
  exp : Exposure P ch C₀ F
  back : P.P.a.a = B.Tbar
  stop : A.T = B.T
  field : Residence.Field bg P μ (a.J.map H.hom).verts o
  floor : Enough P bg (a.J.map H.hom)
  fee : wallet bg A.b^16 ≤ C
  band : zoom F ≤ wallet bg A.b^6

abbrev Allowed (a : Route r H) (B : Coarse.Kit) (P : Trial A) (μ : ℝ)
    (Y : a.J.verts → ℝ → PhasePoint) :=
  ∀ x, Residence.Admit B P μ (code a x) (Y x)

abbrev RightGraph (a : Route r H) (l : Level A.n (zoom F) μ C) (B : Coarse.Kit)
    (P : Trial A) (G : SimpleGraph a.J.verts) (S : Finset a.J.verts)
    (o : Option (Physical.Edge A.n)) (Y : a.J.verts → ℝ → PhasePoint) :=
  Evidence l G S B P (a.J.map H.hom).verts o (code a) Y


end
end NewtonI.TwoChords.Paper

