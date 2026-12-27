import NewtonI.Single.Test

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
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

open Reduction
set_option maxRecDepth 500
set_option maxHeartbeats 430000
variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (rel : Relates P B bg v)
include r₁ in
theorem one_hard (h : Marks P o σ) (tree : q.tree.IsTree)
    (test : Checks P bg o tree v a₁ b₁)
    (sz : chordCycleLen q.tree s(a₁,b₁) ≤ 300) :
    roughOneHard q.tree tree y₁ (flags σ) s(a₁,b₁) := by
  let J := (treePath q.tree tree a₁ b₁).toSubgraph
  have s := path_size tree a₁ b₁ sz
  have hi := r₁.low_tree J (Walk.toSubgraph_connected _)
    (tree.isAcyclic.subgraph _) (by rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; exact s)
  have u (l r : H.verts) (w : roughOnHard q.tree tree y₁ (flags σ) s(a₁,b₁) l r) :
      s(l,r) ∈ Reduction.edges J ∧ threshold P.N < P.eventW (embedEdge H s(l,r)) ∧
      q.tree.dist y₁ l + 1 = q.tree.dist y₁ r := by
    obtain ⟨⟨e,rfl,a⟩,f,g⟩ := w
    refine ⟨?_,hard_event (h.heavy a),(treeParent_spec q.tree tree y₁ _ e).2⟩
    simpa [Reduction.edges,J] using path_edge tree (flags_le σ a) f g
  intro l r l' r' b b'
  obtain ⟨e,t,m⟩ := u l r b
  obtain ⟨e',t',m'⟩ := u l' r' b'
  have key := only_hard _ (fun e => P.eventW (embedEdge H e)) P.G.N_one ch.hTree s
    (Checks.tint tree test) hi e e' t t'
  rcases Sym2.eq_iff.mp key with g|g
  · exact g.2
  rw [g.1,g.2] at m; omega

end
end NewtonI.Coarse.Single
