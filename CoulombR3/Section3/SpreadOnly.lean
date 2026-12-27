import CoulombR3.Section3.SpreadTrigger
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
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


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (occ : Occurrence r B A b₀ η a₁ b₁ k hn hc I₀ (a.J.map H.hom) S₀)
    (rk : graphNullity (a.J.map H.hom).coe ≤ 1)

include rk in
lemma retained_of_ne (m : e₀ ∈ (a.J.map H.hom).edgeSet) (miss : e₀ ∉ Set.range (label a.q))
    (p : f₀ ∈ (a.J.map H.hom).edgeSet) (h : f₀ ≠ e₀) : f₀ ∈ keptSet a := by
  have c := count_inside a.tree a.held a.conn
  rw [rank_map _ a.conn] at c
  have l := Finset.card_le_one.mp (c.le.trans rk)
  refine Finset.mem_inter.mpr ⟨?_,(Set.Finite.mem_toFinset _).mpr p⟩
  by_contra u
  apply h
  apply l
  · exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr (Subgraph.edgeSet_mono (mapped_le a.J) p),u⟩,
      (Set.Finite.mem_toFinset _).mpr p⟩
  · exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr (Subgraph.edgeSet_mono (mapped_le a.J) m),
        mt (mem_retained _).mp miss⟩,(Set.Finite.mem_toFinset _).mpr m⟩

include rk vc occ in
lemma missing_min (ap : 0 < A) (u : a.cut = none) :
    ∃ e ∈ S₀, e ∉ Set.range (label a.q) ∧ ∀ f ∈ S₀,
      Section3.total B A (labels hn hc) e ≤ Section3.total B A (labels hn hc) f := by
  have rank : graphNullity a.J.coe = 1 := by
    rw [rank_map _ a.conn]
    exact le_antisymm rk (occ.full.trans occ.grows)
  obtain ⟨E,cy,rfl⟩ := inner_loop occ.cy occ.subset
  obtain ⟨X,Y,_,_,core,_,_,_,_,_,low⟩ := vc.2.1.info
  obtain ⟨x,rfl,p,v⟩ := low u rank
  rw [unique_loop rank cy] at p v
  refine ⟨onEdges a.J x,Finset.mem_image_of_mem _ p,?_,?_⟩
  · rintro ⟨j,h⟩
    rw [onEdges_eq] at h
    have eq : j.val = embedEdge a.J x := embed_inj H h
    have d : j.val ∈ a.q.order.π.core := by
      rw [eq,core]
      exact List.mem_toFinset.mpr (by exact List.mem_cons_self)
    have lost : TreeVolume.lost a.q j := by
      rw [TreeVolume.lost,Order.forest,Coordinates.Plan.tree,edgeSet_deleteEdges]
      exact fun z => z.2 (Finset.mem_union_right _ d)
    have inside : j.val ∈ a.J.edgeSet := by
      rw [eq,← a.J.image_coe_edgeSet_coe]
      exact ⟨x,(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp
        (cyclic_iff.mpr ⟨E,cy,p⟩)).1,rfl⟩
    have pos : 0 < insideCost a.q a.J := Finset.card_pos.mpr ⟨j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,lost,inside⟩⟩
    exact (a.rank_one rank.le).not_gt pos
  · intro f m
    obtain ⟨y,q,rfl⟩ := Finset.mem_image.mp m
    rw [onEdges_eq,onEdges_eq,weight_id ap vc.1]
    exact v y q

end
end CoulombR3.Section3.Spread
