import NewtonI.Coarse.Integrate

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {r M₀ : ℕ} {b₁₀ : Ed q → RoughPin} {z₄ : PhasePoint}
  {anchor : (Ed q → RoughPin) → ℝ} {E : Set (TreeVolume.Config (Ed q))}
  {data : RoughFieldData B.Tbar B.T} {J : H.coe.Subgraph}
  {ν : Ed q → Measure RoughPin} {τ : ℝ} {s₁ : ℝ}

open Reduction
def Grown (P : Trial A) (J : H.coe.Subgraph) :=
  ∃ (I : (Complete A.n).Subgraph) (η α b : ℝ) (g k : ℕ), 0 < α ∧ η < 1/100 ∧
    Ended P.N η α b P.eventW g k I (J.map H.hom)

lemma Grown.stable (v : Grown P J) (sub : q.tree ≤ H.coe)
    (r : x ∈ J.verts) (u : Marks P o σ) : Stable J x σ := by
  intro y a
  obtain ⟨I,η,α,b,g,k,hα,he,done⟩ := v
  have end₁ := transfer_seed J hα done
  have adj := sub (flags_le σ a)
  have e : s(x,y) ∈ J.edgeSet := by
    by_contra n
    apply end₁.2.1 (J ⊔ H.coe.subgraphOfAdj adj)
    refine .inl ⟨x,r,y,adj,n,?_,rfl⟩
    exact (Real.rpow_le_rpow_of_exponent_le P.one
      (by linarith : η ≤ 7/10)).trans_lt (hard_event (u.heavy a))
  exact J.edge_vert (show J.Adj y x from (show J.Adj x y from e).symm)

def SeedTree (q : Branch H) (J : H.coe.Subgraph) :=
  eight J q.tree ∧ ∃ Y : List (Sym2 J.verts),
    q.tree ⊓ J.spanningCoe = restoreBridges J.spanningCoe (Y.map (embedEdge J))

lemma Grown.held (v : Grown P J) (tree : q.tree.IsTree) (m : SeedTree q J) :
    Held tree J := by
  obtain ⟨I,η,α,b,g,k,hα,he,done⟩ := v
  have con := (transfer_seed J hα done).2.2.2.1
  obtain ⟨s,Y,eq⟩ := m
  refine ⟨?_,s⟩
  intro l hl r hr
  let f : J.coe →g J.spanningCoe := ⟨Subtype.val,fun h => h⟩
  have a : J.spanningCoe.Reachable l r := (con.coe.preconnected ⟨l,hl⟩ ⟨r,hr⟩).map f
  have lt : restoreBridges J.spanningCoe (Y.map (embedEdge J)) ≤ q.tree := eq.symm.le.trans inf_le_left
  have ac : (J.spanningCoe.deleteEdges {e | e ∈ Y.map (embedEdge J)}).IsAcyclic := by
    intro u p h
    have z := (survive _ _).trans lt
    exact tree.isAcyclic (p.mapLe z) (h.mapLe z)
  rw [eq]
  exact ((restoreBridges_isAcyclic_and_reachable _ _ ac).2 l r).mpr a

def ExteriorTest (J : H.coe.Subgraph) (bg : Physical.Background) (o : Orientation q)
    (tree : q.tree.IsTree) (P : Trial A) (v : Times q) :=
  Grown P J ∧ ∃ y z, ChordTest P bg o v tree y z ∧ s(y,z) ∉ J.edgeSet

def SectionPins (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ : ℝ)
    (p : PinLedger.Plan H) (l : List (Replay.Move H.verts)) (o : Orientation q)
    (x : H.verts) (use : Set (Ed q)) (a d : ℝ) (tree : q.tree.IsTree) (J : H.coe.Subgraph)
    (b : Ed q → RoughPin) (z : PhasePoint) (s : ℝ) (E : Set (Subtype (outside J) → RoughPin)) :=
  ∀ u ∈ E, ∃ P : Trial A, ∃ t₀,
    Sampled P ch Mp C₀ p l o x use a d (TreeVolume.attach tree x J o b u) z s t₀ ∧
      ExteriorTest J bg o tree P (observedTimes (TreeVolume.attach tree x J o b u))

end
end NewtonI.Coarse
