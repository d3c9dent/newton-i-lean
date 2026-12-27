import NewtonI.Spread.Scene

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

include rk in
lemma retained_of_ne (m : e₀ ∈ (t₁.J.map H.hom).edgeSet) (miss : e₀ ∉ Set.range (label t₁.q))
    (p : f₀ ∈ (t₁.J.map H.hom).edgeSet) (h : f₀ ≠ e₀) : f₀ ∈ keptSet t₁ := by
  have c := count_inside t₁.tree t₁.held t₁.conn
  rw [rank_map _ t₁.conn] at c
  have l := Finset.card_le_one.mp (c.le.trans rk)
  refine Finset.mem_inter.mpr ⟨?_,(Set.Finite.mem_toFinset _).mpr p⟩
  by_contra u
  apply h
  apply l
  · exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr (Subgraph.edgeSet_mono (mapped_le t₁.J) p),u⟩,
      (Set.Finite.mem_toFinset _).mpr p⟩
  · exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr (Subgraph.edgeSet_mono (mapped_le t₁.J) m),
        mt (mem_retained _).mp miss⟩,(Set.Finite.mem_toFinset _).mpr m⟩

include rk vc occ in
lemma missing_min (u : t₁.cut = none) :
    ∃ e ∈ S₀, e ∉ Set.range (label t₁.q) ∧ ∀ f ∈ S₀,
      P.eventW e ≤ P.eventW f := by
  have rank : graphNullity t₁.J.coe = 1 := by
    rw [rank_map _ t₁.conn]
    exact le_antisymm rk (occ.full.trans occ.grows)
  obtain ⟨E,cy,rfl⟩ := inner_loop occ.cy.cycle occ.subset
  obtain ⟨X,Y,_,_,core,_,low⟩ := vc.1.inside
  obtain ⟨x,rfl,p,v⟩ := low u rank
  rw [unique_loop rank cy] at p v
  refine ⟨onEdges t₁.J x,Finset.mem_image_of_mem _ p,?_,?_⟩
  · rintro ⟨j,h⟩
    rw [onEdges_eq] at h
    have eq : j.val = embedEdge t₁.J x := embed_inj H h
    have d : j.val ∈ t₁.q.order.π.core := by
      rw [eq,core]
      exact List.mem_toFinset.mpr (by exact List.mem_cons_self)
    have lost : TreeVolume.lost t₁.q j := by
      rw [TreeVolume.lost,Order.forest,Coordinates.Plan.tree,edgeSet_deleteEdges]
      exact fun z => z.2 (Finset.mem_union_right _ d)
    have inside : j.val ∈ t₁.J.edgeSet := by
      rw [eq,← t₁.J.image_coe_edgeSet_coe]
      exact ⟨x,(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp
        (cyclic_iff.mpr ⟨E,cy,p⟩)).1,rfl⟩
    have pos : 0 < insideCost t₁.q t₁.J := Finset.card_pos.mpr ⟨j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,lost,inside⟩⟩
    exact (t₁.rank_one rank.le).not_gt pos
  · intro f m
    obtain ⟨y,q,rfl⟩ := Finset.mem_image.mp m
    rw [onEdges_eq,onEdges_eq]
    exact v y q

end
end NewtonI.Spread
