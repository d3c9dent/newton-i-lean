import NewtonI.Spread.Price
import CoulombR3.Section3.SpreadMonotone

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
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

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

structure Scene (P : Trial A) (bg : Background) (I J : Full A.n) (S : Finset (PairId A.n))
    (k : ℕ) (a b : ℝ) : Prop where
  init : InitialGraph P bg I
  gr : Seed.Grown P bg I J
  cy : Seed.Cycle P bg I S k a b

namespace Scene
variable (o : Scene P bg I₀ J₀ S₀ k a₁ b₁)
include o

lemma subset : (↑S₀ : Set _) ⊆ J₀.edgeSet := o.cy.subset.trans (Subgraph.edgeSet_mono o.gr.ended.2.2.1)

lemma full : 1 ≤ graphNullity I₀.coe := by
  have inj : Injective I₀.hom := fun _ _ h => Subtype.ext h
  obtain ⟨E,u,_⟩ := pullloop inj o.cy.cycle (by
    intro x y s
    have b : I₀.Adj x y := o.cy.subset s
    exact ⟨⟨_,I₀.edge_vert b⟩,⟨_,I₀.edge_vert b.symm⟩,b,rfl,rfl⟩)
  exact cycle_rank u

lemma grows : graphNullity I₀.coe ≤ graphNullity J₀.coe := by
  rw [rank_formula o.init.1,rank_formula o.gr.connected]
  exact (rising o.init.1 o.gr.ended.1).2.2

lemma one (h : graphNullity J₀.coe ≤ 1) :
    I₀.edgeSet = ↑S₀ ∧ ∀ e ∈ S₀, P.N^b₁ ≤ P.eventW e := by
  obtain ⟨x,y⟩ := o.cy.tests.resolve_right (by have := o.grows;omega)
  exact ⟨x.symm,y⟩

lemma zero (h : graphNullity J₀.coe ≤ 1) : Reduction.loss P.N P.eventW J₀ ≤ 0 := by
  obtain ⟨s,v⟩ := o.one h
  have u := o.full
  rw [rank_formula o.init.1] at u
  have g := only_grow P.one (seedEta_pos bg).le o.init.1 u (w:=P.eventW)
    (fun e m => (Real.one_le_rpow P.one o.cy.params.range.2.1.le).trans
      (v _ (show e ∈ (↑S₀ : Set _) from s ▸ m))) o.gr.ended.1
    (by rwa [←rank_formula o.gr.connected])
  apply Finset.sum_nonpos
  intro e m
  exact max_le le_rfl (neg_nonpos.mpr (div_nonneg
    (Real.log_nonneg (g e ((Set.Finite.mem_toFinset _).mp m))) (Real.log_nonneg P.one)))

end Scene

end
end NewtonI.Spread

