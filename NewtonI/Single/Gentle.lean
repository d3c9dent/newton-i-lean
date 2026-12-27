import NewtonI.Single.Fork
import NewtonI.Single.Far
import NewtonI.Single.Weight

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 480
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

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

variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (rel : Relates P B bg v)
variable {h : Ed q}
open Reduction
include r₁ in
lemma gentle (away : Away o (o.father h)) (k : Marks P o σ)
    {desk : Desk q (o.father h)} (km : desk.marks = σ)
    (hg : Specified P (physicalEdge P q h))
    (s : Across desk.tree (o.father h) (o.child h) a₁ b₁)
    (sz : q.tree.dist a₁ b₁ ≤ 8) (t : Checks P bg o desk.tree v a₁ b₁) :
    Gentle desk (o.child h) a₁ b₁ := by
  let J := (treePath q.tree desk.tree a₁ b₁).toSubgraph
  have r := path_size desk.tree a₁ b₁ (show q.tree.dist a₁ b₁ + 1 ≤ 300 by omega)
  have hi := r₁.low_tree J (Walk.toSubgraph_connected _) (desk.tree.isAcyclic.subgraph _)
    (by rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)];exact r)
  have hj : h.val ∈ Reduction.edges J := by
    rw [o.names]
    have u := path_edge (a₁:=a₁) (b₁:=b₁) desk.tree (father_adj o h).symm
      (List.mem_toFinset.mpr s.2) (List.mem_toFinset.mpr s.1)
    simpa [Reduction.edges,J] using u
  intro y b hy
  refine ⟨b.1,?_⟩
  intro hv ad
  rw [km] at ad
  obtain ⟨f,_,g⟩ := hy
  let i : Ed q := incoming desk.tree (o.father h) ⟨y,b.1⟩
  have hi₀ : i.val ∈ Reduction.edges J := by
    have e := path_edge desk.tree (flags_le _ ad.symm) f g
    change s(y,treeParent q.tree desk.tree (o.father h) y hv) ∈ Reduction.edges J
    simpa [Reduction.edges,J] using e
  have en : h.val = i.val := forbid_hard _ (fun l => P.eventW (embedEdge H l))
    P.G.N_one (tiny_delta bg h₀) r (Checks.tint desk.tree t) hi hj hi₀
    (strong r₁.ready.toPrefixOK hg) (hard_event (k.heavy ad.symm))
  exact b.2 ((away.endpoints desk.tree ⟨y,b.1⟩).1.symm.trans
    (congrArg o.child (Subtype.ext en.symm)))

end
end NewtonI.Coarse.Single
