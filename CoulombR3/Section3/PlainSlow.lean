import CoulombR3.Section3.PlainRank
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

lemma marked_forest (u : Request r B A ε D₀ Z b₀ k i hn hc m₀)
    (s : Result r B A k i hn hc m₀ q) (l : Lane P B U r.p A d bM)
    {e : Sym2 H.verts} (low : embedEdge H e ∈ Pins.actualF (labels hn hc) r.ν) :
    e ∉ q.order.π.omitted := by
  have h := (Finset.mem_filter.mp low).2.2
  unfold Pins.upper at h
  rw [r.start] at h
  obtain ⟨_,b,_,_,_,adj⟩ := l.tests.fusion (PinMoment.edge H hn hc e) h
  have np : 1 < P.N := by linarith [l.table.large]
  have ph : P.N^r.ζ < cost B A H hn hc e := by
    refine lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt np ?_) b
    linarith [r.p.hnu_lt,r.hz,r.hu']
  intro out
  have mem : e ∈ covered q.order.moves := by
    rw [Order.moves,covered_append]
    rcases Finset.mem_union.mp out with a|a
    · exact Finset.mem_union_left _ a
    rcases Finset.mem_union.mp a with a|a
    · exact False.elim <| ph.not_ge (designated u.permit np.le (e:=e)
        (by rw [← s.choice]; simpa using a))
    exact Finset.mem_union_right _ a
  have book := s.gen.record.full.book rfl s.gen.sound.blank.rooted
  obtain ⟨j,E,t,p,_⟩ := group_of_high book mem ph
    (fun j h => available u.slot np.le (h.trans_le s.gen.sound.drop.len))
  obtain ⟨f,m,ne,g⟩ := PinMoment.beside (hn:=hn) (hc:=hc) t.loop t.mem
  have z := b.trans ((t.least _ m ne).trans (adj _ g))
  refine (Real.rpow_lt_rpow_of_exponent_lt np ?_).not_ge z
  unfold LocalTestParams.rho LocalTestParams.sigma
  linarith [r.p.hnu_lt,r.p.hlam_pos]

lemma marked_retained (u : Request r B A ε D₀ Z b₀ k i hn hc m₀)
    (s : Result r B A k i hn hc m₀ q) (l : Lane P B U r.p A d bM)
    (e : Sym2 (Fin n)) (m : e ∈ H.edgeSet)
    (h : e ∈ Pins.actualF (labels hn hc) r.ν) :
    e ∈ retained H q.tree := by
  rw [← H.image_coe_edgeSet_coe] at m
  obtain ⟨f,a,rfl⟩ := m
  have y : f ∈ q.order.forest.edgeSet := by
    rw [Order.forest,Plan.tree,edgeSet_deleteEdges]
    exact ⟨a,marked_forest u s l h⟩
  exact Finset.mem_image.mpr ⟨f,SimpleGraph.mem_edgeFinset.mpr (edgeSet_mono s.sub.1 y),rfl⟩
end
end CoulombR3.Section3.FirstEquality
