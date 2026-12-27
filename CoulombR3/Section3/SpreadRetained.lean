import CoulombR3.Section3.SpreadSliding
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

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable {m₀ : Mode H}

theorem forest_high (slot : i ≤ r.g) (np : 1 ≤ P.N)
    (permit : Permit r B A b₀ k hn hc m₀) (s : Result r B A k i hn hc m₀ q) :
    ∀ {u v}, H.coe.Adj u v → P.N^coarse r H m₀ < cost B A H hn hc s(u,v) →
    ¬q.tree.Adj u v → q.order.forest.Reachable u v := by
  intro u v h b no
  have out : s(u,v) ∈ q.order.π.omitted := by
    by_contra z
    exact no (s.sub.1 (deleteEdges_adj.mpr ⟨h,z⟩))
  have mem : s(u,v) ∈ covered q.order.moves := by
    rw [Order.moves,covered_append]
    rcases Finset.mem_union.mp out with a|a
    · exact Finset.mem_union_left _ a
    rcases Finset.mem_union.mp a with a|a
    · have z : Given H m₀ = some s(u,v) := by rw [← s.choice]; simpa using a
      rw [coarse,z,ite_eq_right (by simp)] at b
      cases m₀ with
      | plain => contradiction
      | specified J ξ cut =>
        change SeedInfo r B A b₀ k hn hc J cut at permit
        obtain ⟨f,hf,m⟩ := Option.map_eq_some_iff.mp z
        have y := (permit.ask f hf).2
        rw [m] at y
        exact (y.not_gt b).elim
    exact Finset.mem_union_right _ a
  have book := s.gen.record.full.book rfl s.gen.sound.blank.rooted
  obtain ⟨j,E,t,p,_⟩ := group_of_high book mem b
    (fun j h => at_slot slot np (h.trans_le s.gen.sound.drop.len))
  apply Coordinates.around t.loop t.mem
  intro i j m ne
  exact (show q.order.forest.Adj i j from p _ m ne).reachable

include vc
lemma lost_small (ap : 0 < A) (g : loose a pair) {j : Ed a.q}
    (m : OnPath a.tree pair.1.val pair.2.val j) (no : lost a.q j) :
    Section3.total B A (labels hn hc) (side a pair) ≤ (n:ℝ)^coarse r H a.mode := by
  have z := (physical vc.1.phys.first).size
  have np : 1 ≤ P.N := by rw [z]; exact_mod_cast (show 1 ≤ n by omega)
  rw [weight_id ap vc.1,←z]
  by_contra! v
  have h := forest_high vc.1.slot np vc.1.permit vc.2.1 (a.J.adj_sub g.1) v g.2
  let p := h.some
  have b : p.bypass.mapLe vc.2.1.sub.1 = treePath _ a.tree pair.1.val pair.2.val :=
    eq_treePath_of_isPath _ a.tree (p.bypass_isPath.mapLe _)
  unfold OnPath at m
  rw [←b,Walk.edges_mapLe_eq_edges] at m
  exact no (p.bypass.edges_subset_edgeSet m)

end
end CoulombR3.Section3.Spread
