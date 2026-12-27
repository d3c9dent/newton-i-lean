import NewtonI.Coarse.Clock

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

variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
open Reduction
def Checks (P : Trial A) (bg : Physical.Background) (o : Orientation q)
    (tree : q.tree.IsTree) (v : Times q) (a b : H.verts) :=
  ∀ j, OnPath tree a b j → Live P (o.child j) (o.father j) ∧
    v j ∉ P.pointBad (physicalEdge P q j) (d2 bg)

lemma Checks.tint (tree : q.tree.IsTree) (a : Checks P bg o tree v a₁ b₁) :
    ∀ e ∈ Reduction.edges (treePath q.tree tree a₁ b₁).toSubgraph,
      P.N^(-alpha0) ≤ P.eventW (embedEdge H e) := by
  intro e h
  have mem : e ∈ (treePath q.tree tree a₁ b₁).edges :=
    by simpa [Reduction.edges] using h
  let j : Ed q := ⟨e,(treePath q.tree tree a₁ b₁).edges_subset_edgeSet mem⟩
  change P.N^(-alpha0) ≤ P.G.w (physicalEdge P q j)
  rw [physicalW P o]
  exact (a j mem).1

namespace View
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
include r₁

lemma low_tree (J : q.tree.Subgraph)
    (con : J.Connected) (ac : J.coe.IsAcyclic) (sz : J.edgeSet.ncard ≤ 302) :
    ∏ e ∈ Reduction.edges J, P.eventW (embedEdge H e) ≤ P.N^(1+dTree bg err) := by
  let W := asSub r₁.scheme.within J
  have edge : (W.map H.hom).edgeSet = embedEdge H '' W.edgeSet := Subgraph.edgeSet_map ..
  have ec : (W.map H.hom).edgeSet.ncard = W.edgeSet.ncard := by
    rw [edge,Set.ncard_image_of_injective _ (embed_inj H)]
  have vc : (W.map H.hom).verts.ncard = W.verts.ncard :=
    Set.ncard_image_of_injective _ (show Function.Injective H.hom from Subtype.val_injective)
  have c : W.Connected := ⟨con.coe⟩
  have tree : (W.map H.hom).coe.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨(c.map H.hom).coe,?_⟩
    have k := (isTree_iff_connected_and_card.mp (show W.coe.IsTree from ⟨c.coe,ac⟩)).2
    rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,Nat.card_coe_set_eq] at k ⊢
    rwa [ec,vc]
  have t := (r₁.setup.base.graphs rfl P r₁.ready.rankOK).1
  have h : 302 ≤ k1 bg err := le_trans (by decide : 302 ≤ Physical.kLim) (k1_ge_lim bg err)
  have b := t _ (c.map H.hom) tree.isAcyclic
    ((ec.trans_le (show W.edgeSet.ncard ≤ 302 from sz)).trans h)
  change ∏ e ∈ Reduction.edges (W.map H.hom), P.eventW e ≤ _ at b
  have eq : Reduction.edges (W.map H.hom) = (Reduction.edges W).image (embedEdge H) := by
    ext e; simp [Reduction.edges,edge]
  rw [eq,Finset.prod_image (embed_inj H).injOn] at b
  exact b

theorem one (h : Marks P o σ) (tree : q.tree.IsTree)
    (test : Checks P bg o tree v a₁ b₁)
    (sz : chordCycleLen q.tree s(a₁,b₁) ≤ 300) :
    roughOneHard q.tree tree x (flags σ) s(a₁,b₁) := by
  let J := (treePath q.tree tree a₁ b₁).toSubgraph
  have s := path_size tree a₁ b₁ sz
  have hi := r₁.low_tree J (Walk.toSubgraph_connected _)
    (tree.isAcyclic.subgraph _) (by rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; exact s)
  have u (l r : H.verts) (w : roughOnHard q.tree tree x (flags σ) s(a₁,b₁) l r) :
      s(l,r) ∈ Reduction.edges J ∧ threshold P.N < P.eventW (embedEdge H s(l,r)) ∧
      q.tree.dist x l + 1 = q.tree.dist x r := by
    obtain ⟨⟨e,rfl,a⟩,f,g⟩ := w
    refine ⟨?_,hard_event (h.heavy a),(treeParent_spec q.tree tree x _ e).2⟩
    simpa [Reduction.edges,J] using path_edge tree (flags_le σ a) f g
  intro l r l' r' b b'
  obtain ⟨e,t,m⟩ := u l r b
  obtain ⟨e',t',m'⟩ := u l' r' b'
  have key := only_hard _ (fun e => P.eventW (embedEdge H e)) P.G.N_one ch.hTree s
    (Checks.tint tree test) hi e e' t t'
  rcases Sym2.eq_iff.mp key with g|g
  · exact g.2
  rw [g.1,g.2] at m; omega
end View

end
end NewtonI.Coarse
