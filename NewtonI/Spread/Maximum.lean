import NewtonI.Spread.Pressure
import NewtonI.Spread.Only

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

variable (vc : Agrees P t₁)
  (occ : Scene P bg I₀ (subgraph t₁) S₀ k a₁ b₁)
  (rk : graphNullity (subgraph t₁).coe ≤ 1)


  (st : P.Stopped) (wm : e₀ ∈ S₀) (sel : removed t₁ = selectCut P e₀)
include occ rk in
lemma alternative (p : e₀ ∈ S₀) (miss : e₀ ∉ Set.range (label t₁.q)) (f : PairId A.n) :
    ∃ g ∈ keptSet t₁, g ∈ S₀ ∧ g ≠ f := by
  have d : ({e₀,f} : Finset _).card < S₀.card :=
    lt_of_le_of_lt (Finset.card_insert_le _ _) (by
      rw [Finset.card_singleton]
      exact loop_card occ.cy.cycle)
  obtain ⟨g,mem,z⟩ := Finset.exists_mem_notMem_of_card_lt_card d
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at z
  exact ⟨_,retained_of_ne rk (occ.subset p) miss (occ.subset mem) z.1,mem,z.2⟩

include vc occ rk st wm sel in
lemma maximum (t : f₀ ∈ (t₁.J.map H.hom).edgeSet)
    (hi : P.N^x ≤ P.eventW f₀) :
    ∃ f ∈ keptSet t₁, P.N^x ≤ P.eventW f ∧
      ∃ g ∈ keptSet t₁, g ∈ S₀ ∧ g ≠ f := by
  have finish (e : PairId A.n) (p : e ∈ S₀) (miss : e ∉ Set.range (label t₁.q))
      (gain : ∃ f ∈ keptSet t₁, P.eventW e ≤ P.eventW f) :
      ∃ f ∈ keptSet t₁, P.N^x ≤ P.eventW f ∧
        ∃ g ∈ keptSet t₁, g ∈ S₀ ∧ g ≠ f := by
    by_cases h : f₀ = e
    · obtain ⟨f,l,u⟩ := gain
      subst f₀
      exact ⟨f,l,hi.trans u,alternative occ rk p miss _⟩
    exact ⟨_,retained_of_ne rk (occ.subset p) miss t h,hi,alternative occ rk p miss _⟩
  unfold selectCut at sel
  split at sel
  next h =>
    obtain ⟨f,l,j,u,_⟩ := pressured h st (occ.subset wm) occ.gr.ended.2.1
    have miss := off_tree vc sel
    exact finish _ wm miss ⟨f,retained_of_ne rk (occ.subset wm) miss l j,u.le⟩
  obtain ⟨e,p,y,z⟩ := missing_min vc occ rk (Option.map_eq_none_iff.mp sel)
  obtain ⟨f,l,u,_⟩ := alternative occ rk p y e
  exact finish _ p y ⟨f,l,z _ u⟩

include vc occ rk st wm sel in
theorem single_price
    (t : f₀ ∈ (t₁.J.map H.hom).edgeSet)
    (hi : P.N^(M-θ) ≤ P.eventW f₀) :
    coreInv P t₁ ≤ P.N^(θ-M-b₁) := by
  obtain ⟨f,l,u,g,v,w,y⟩ := maximum vc occ rk st wm sel t hi
  have np := P.nn
  rw [show θ-M-b₁ = 0-((M-θ)+b₁) by ring]
  refine Speed.earned (t:=t₁) (P:=P) (F:={f,g}) (Finset.insert_subset l (Finset.singleton_subset_iff.mpr v)) ?_
    (occ.zero rk)
  rw [Real.rpow_add np,Finset.prod_pair y.symm]
  exact mul_le_mul u ((occ.one rk).2 g w) (by positivity) ((by positivity : (0:ℝ) ≤ P.N^(M-θ)).trans u)

end
end NewtonI.Spread

