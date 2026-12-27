import CoulombR3.Section2.ReduceBoundSeed
import CoulombR3.Section2.ReducePhysical
import CoulombR3.Section2.SyncEndpoint
import CoulombR3.Section2.DominantTrees
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync CoulombR3.Section1 MeasureTheory
set_option maxHeartbeats 4000000
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) paperEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

def SeedResult (G : SimpleGraph V) (A : G.Subgraph) (o : A.verts) (F : SimpleGraph V)
    (w : Sym2 V → ℝ) (a b γ : ℕ → ℝ) (q : Sym2 V → ℝ → ℝ)
    (N : ℝ) (g : ℕ) (p : Option (Sym2 A.verts)) :=
    let ε := fun n => N^(-(2*γ n))
    let M := F.deleteEdges A.edgeSet
    let I := F.comap (Subtype.val : A.verts → V)
    ∃ (X : List (Sym2 V)) (Y : List (Sym2 A.verts)) (P : List (Sym2 V)) (j : ℕ), j ≤ X.length ∧ ScheduledInternal A.coe I (w ∘ embedEdge A) a b j p Y ∧
      let Z := Y.map (embedEdge A)
      let T := restoreBridges A.spanningCoe Z
      let D := trim G A.spanningCoe P
      let R := restoreBridges A.spanningCoe P ⊔ M
      let L := X ++ Z
      (A.spanningCoe.deleteEdges {e | e ∈ P}).IsAcyclic ∧
      (∃ S Q, firstPrune D R o.val S Q ∧
        Schedule D R (some (R.connectedComponentMk o.val)) (priority R w) a b 0 S X j) ∧
      (∀ e ∈ X, e ∉ A.edgeSet) ∧ L.Nodup ∧ L.length ≤ 2*graphNullity G ∧
      F ≤ G.deleteEdges {e | e ∈ L} ∧
      (∀ e ∈ I.edgeSet, embedEdge A e ∈ (G.deleteEdges {e | e ∈ L}).edgeSet) ∧
      (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧ (restoreBridges G L).IsTree ∧
      restoreBridges G L ⊓ A.spanningCoe = T ∧
      let U := G.deleteEdges {e | e ∈ L}
      (∀ e ∈ X, Indexed G U w q a b ε 0 j e) ∧
      (∀ f ∈ Y, p ≠ some f → Indexed G U w q a b ε j (j+Y.length) (embedEdge A f)) ∧
      j + Y.length < 2*g ∧
      (∀ u v, u ∈ A.verts → v ∈ A.verts → ∀ t : U.Walk u v, t.IsPath →
        ∀ e ∈ t.edges, e ∈ A.edgeSet) ∧
      (∀ u v, G.Adj u v → ¬ (restoreBridges G L).Adj u v → s(u,v) ∉ A.edgeSet →
        ∀ path : (restoreBridges G L).Walk v u, path.IsPath →
          (∃ e ∈ path.edges, e ∈ A.edgeSet) → 8 ≤ (path.edges.toFinset \ edges A).card) ∧
      (∀ f, p = some f → embedEdge A f ∈ L ∧ embedEdge A f ∉ (restoreBridges G L).edgeSet) ∧
      (p = none → graphNullity A.coe = 1 →
        ∃ x : Live A.coe I, Y = [x.val] ∧ x.val ∈ cyclic A.coe ∧
          (∀ e ∈ cyclic A.coe, w (embedEdge A x.val) ≤ w (embedEdge A e)) ∧
          ∃ P K, Pruned left right none (Finset.univ : Finset (Live A.coe I)) K P ∧
            Core left right none K ∧ x ∈ K ∧
            ((∃ Q, Run left right none (fun e => w (embedEdge A e.val)) a b j K [x] Q ∅) ∨
            (Ready left right none K j (fun e => w (embedEdge A e.val)) a b ∧
             Chords K (K.erase x) (w ∘ embedEdge A) ∧ (liftGraph (K.erase x)).IsAcyclic))) ∧
      ∃ S Q W H, firstPrune D R o.val S Q ∧
        Journal D R (some (R.connectedComponentMk o.val)) (priority R w) a b 0 S X j W H ∧
        ∃ (inner : A.verts → A.verts) (z : V → V),
          InsideTrace A.coe I (w ∘ embedEdge A) (q ∘ embedEdge A) N a b γ j p Y inner ∧
          BoundTrace D R (some (R.connectedComponentMk o.val)) (priority R w) a b
            (fun v => z (pick v)) (BatchSync G U q w N γ) 0 S X j W H ∧
          Assignment (A.coe.deleteEdges {e | e ∈ Y}) inner ∧
          Assignment U z ∧ (∀ x : A.verts, z x.val = (inner x).val) ∧
          (∀ x y, U.Reachable x y → y ∈ A.verts → z x ∈ A.verts) ∧
          (∀ v e, (v,e) ∈ Q++W → e.val ∈ U.edgeSet ∧
            ∃ x y, s(x,y) = e.val ∧ R.connectedComponentMk y = v ∧
              (U.deleteEdges {e.val}).Reachable (z y) x) ∧
          ∀ f x y, ((A.coe.deleteEdges {e | e ∈ Y}).deleteEdges {f}).Reachable (inner y) x →
            (U.deleteEdges {embedEdge A f}).Reachable (z y.val) x.val

local instance (priority := high) transferEq (A : G.Subgraph) : DecidableEq A.verts :=
  fun x y => Classical.propDecidable (x = y)

lemma transfer_seed {N η α b : ℝ} {w : Sym2 V → ℝ} {g k : ℕ}
    {I : G.Subgraph} (J : A.coe.Subgraph) (ha : 0 < α)
    (done : Ended N η α b w g k I (J.map A.hom)) :
    Ended N η α b (w ∘ embedEdge A) g k J J := by
  have ec (H : A.coe.Subgraph) : (H.map A.hom).edgeSet.ncard = H.edgeSet.ncard := by
    rw [Subgraph.edgeSet_map]
    exact Set.ncard_image_of_injective _ (embed_inj A)
  have dc (H : A.coe.Subgraph) : d (H.map A.hom) = d H := by
    unfold d
    rw [ec,show (H.map A.hom).verts.ncard = H.verts.ncard from
      Set.ncard_image_of_injective _ (show Function.Injective A.hom from Subtype.val_injective)]
  have diff (H : A.coe.Subgraph) : edges (H.map A.hom) \ edges (J.map A.hom) =
      (edges H \ edges J).image (embedEdge A) := by
    ext e
    simp only [edges,Finset.mem_sdiff,Set.Finite.mem_toFinset,Subgraph.edgeSet_map,
      Finset.mem_image,Set.mem_image]
    change (∃ x ∈ H.edgeSet, embedEdge A x = e) ∧ ¬ (∃ x ∈ J.edgeSet, embedEdge A x = e) ↔ _
    constructor
    · rintro ⟨⟨x,h,rfl⟩,n⟩; exact ⟨x,⟨h,fun z => n ⟨_,z,rfl⟩⟩,rfl⟩
    rintro ⟨x,⟨h,n⟩,rfl⟩
    exact ⟨⟨_,h,rfl⟩,fun ⟨y,z,r⟩ => n (embed_inj A r ▸ z)⟩
  refine ⟨.refl,?_,le_rfl,?_,(ec J).symm.trans_le done.2.2.2.2.1,
    le_add_of_nonneg_right (by positivity)⟩
  · rintro H (⟨u,m,v,h,n,l,_⟩|⟨le,c,r,s,p,f⟩)
    · apply done.2.1 (J.map A.hom ⊔ G.subgraphOfAdj (A.adj_sub h))
      refine .inl ⟨u.val,⟨u,m,rfl⟩,v.val,A.adj_sub h,?_,l,rfl⟩
      rw [Subgraph.edgeSet_map]
      rintro ⟨y,z,t⟩
      exact n (embed_inj A (show embedEdge A y = embedEdge A s(u,v) from t) ▸ z)
    apply done.2.1 (H.map A.hom)
    refine .inr ⟨Subgraph.map_mono le,c.map _,by rwa [dc,dc],?_,?_,?_⟩
    · rwa [diff,Finset.card_image_of_injective _ (embed_inj A)]
    · rw [diff]; intro e he; obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp he; exact p x m
    rw [diff,Finset.filter_image,Finset.card_image_of_injective _ (embed_inj A)]
    exact f
  · let L := J.map A.hom
    let f : L.verts → J.verts := fun x => ⟨x.property.choose,x.property.choose_spec.1⟩
    have back (x : L.verts) : A.hom (f x).val = x.val := x.property.choose_spec.2
    let r : L.coe →g J.coe := ⟨f, by
      intro x y h
      obtain ⟨u,v,m,l,t⟩ := h
      change J.Adj (f x).val (f y).val
      rwa [show (f x).val = u from Subtype.val_injective ((back x).trans l.symm),
        show (f y).val = v from Subtype.val_injective ((back y).trans t.symm)]⟩
    let i : J.verts → L.verts := fun x => ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
    have ri (x : J.verts) : r (i x) = x := Subtype.ext (Subtype.val_injective (back (i x)))
    have c := done.2.2.2.1.coe
    let : Nonempty J.verts := c.nonempty.map f
    constructor
    refine ⟨?_⟩
    intro x y
    simpa only [ri] using (c.preconnected (i x) (i y)).map r

lemma transfer_present {m : ℕ} (H : ConnStampedSubgraph G (Fin m))
    (J : H.1.sub.coe.Subgraph) {w : Sym2 V → ℝ} {t : ℝ}
    (present : ∀ e ∈ cyclicEdgesOutside (J.map H.1.sub.hom) H, t ≤ w e) :
    ∀ e ∈ cyclic H.1.sub.coe, e ∉ J.edgeSet → t ≤ (w ∘ embedEdge H.1.sub) e := by
  intro e he out
  apply present
  obtain ⟨C,⟨v,p,h,rfl⟩,m⟩ := cyclic_iff.mp he
  let f : H.1.sub.coe →g H.1.sub.spanningCoe := ⟨Subtype.val,fun a => a⟩
  have hit : embedEdge H.1.sub e ∈ (p.map f).edges := by
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨_,List.mem_toFinset.mp m,rfl⟩
  have mem := (p.map f).edges_subset_edgeSet hit
  refine ⟨mem,?_,fun b => (isBridge_iff_forall_cycle_notMem mem).mp b _
    (h.map (show Function.Injective f from Subtype.val_injective)) hit⟩
  rw [Subgraph.edgeSet_map]
  rintro ⟨y,z,t⟩
  exact out (embed_inj H.1.sub t ▸ z)
end Blocks
end
end CoulombR3.Section2.Reduction





