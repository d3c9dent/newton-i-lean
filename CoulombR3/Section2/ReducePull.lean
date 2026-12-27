import CoulombR3.Section2.ReduceAnchor
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) pullLiveEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

def ScaleData (G : SimpleGraph V) (w : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (g : ℕ) (N δ β a b ε : ℝ) :=
  (∀ H : G.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β⌉₊+1 →
    ∏ e ∈ edges H, w e ≤ N^(1+δ)) ∧
  ¬ Test (· < ·) G q w (size g β) a b ε

lemma loop_embed {C : Finset (Sym2 A.verts)} (l : loopSet A.coe C) :
    loopSet G (C.image (embedEdge A)) := by
  obtain ⟨v,p,h,rfl⟩ := l
  refine ⟨_,p.map A.hom,h.map (show Function.Injective A.hom from Subtype.val_injective),?_⟩
  rw [Walk.edges_map]
  ext e
  simp [embedEdge]

lemma embed_span (q : Sym2 V → ℝ → ℝ) (C : Finset (Sym2 A.verts)) (h : C.Nonempty) :
    cycleSpan q (C.image (embedEdge A)) (h.image _) = cycleSpan (q ∘ embedEdge A) C h := by
  unfold cycleSpan cycleLeft cycleRight
  rw [Finset.inf'_image,Finset.sup'_image]
  rfl

lemma pull_scale {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g : ℕ} {N δ β a b ε : ℝ}
    (s : ScaleData G w q g N δ β a b ε) (A : G.Subgraph) :
    ScaleData A.coe (w ∘ embedEdge A) (q ∘ embedEdge A) g N δ β a b ε := by
  have edge (H : A.coe.Subgraph) : (H.map A.hom).edgeSet = embedEdge A '' H.edgeSet :=
    Subgraph.edgeSet_map .. 
  have ec (H : A.coe.Subgraph) : (H.map A.hom).edgeSet.ncard = H.edgeSet.ncard := by
    rw [edge,Set.ncard_image_of_injective _ (embed_inj A)]
  have vc (H : A.coe.Subgraph) : (H.map A.hom).verts.ncard = H.verts.ncard :=
    Set.ncard_image_of_injective _ (show Function.Injective A.hom from Subtype.val_injective)
  constructor
  · intro H c ac sz
    have tree : (H.map A.hom).coe.IsTree := by
      refine isTree_iff_connected_and_card.mpr ⟨(c.map A.hom).coe,?_⟩
      have k := (isTree_iff_connected_and_card.mp (show H.coe.IsTree from ⟨c.coe,ac⟩)).2
      rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,Nat.card_coe_set_eq] at k ⊢
      rwa [ec,vc]
    have m := s.1 _ (c.map A.hom) tree.isAcyclic ((ec _).trans_le sz)
    have eq : edges (H.map A.hom) = (edges H).image (embedEdge A) := by
      ext e
      simp [edges,edge]
    rw [eq,Finset.prod_image (embed_inj A).injOn] at m
    exact m
  rintro ⟨C,l,h,z,t⟩
  apply s.2
  refine ⟨_,loop_embed l,h.image _,?_,?_⟩
  · rw [embed_span,cycleMinWeight,Finset.inf'_image]
    exact z
  rcases t with ⟨n,u⟩|⟨H,c,m,r,j,u⟩
  · left
    refine ⟨Finset.card_image_le.trans n,?_⟩
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact u f hf
  right
  refine ⟨H.map A.hom,c.map A.hom,(ec _).trans_le m,?_,?_,?_⟩
  · unfold graphNullity at r ⊢
    rw [card_connectedComponent_eq_one_iff.mpr c.coe,coe_edgeSet_ncard,Nat.card_coe_set_eq] at r
    rwa [card_connectedComponent_eq_one_iff.mpr (c.map A.hom).coe,coe_edgeSet_ncard,
      Nat.card_coe_set_eq,vc,ec]
  · rw [edge,Finset.coe_image]
    exact Set.image_mono j
  · rw [edge]
    rintro _ ⟨e,he,rfl⟩
    exact u e he

lemma scale_sub {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g : ℕ} {N δ β a b ε : ℝ}
    (s : ScaleData G w q g N δ β a b ε) (sub : D ≤ G) :
    ScaleData D w q g N δ β a b ε := by
  refine ⟨fun H c => s.1 (asSub sub H) ⟨c.coe⟩,?_⟩
  rintro ⟨C,l,n,z,t⟩
  apply s.2
  refine ⟨C,loop_mono sub l,n,z,?_⟩
  rcases t with u|⟨B,c,m,r,j,f⟩
  · exact .inl u
  exact .inr ⟨asSub sub B,⟨c.coe⟩,m,r,j,f⟩
lemma minimum_indexed {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g i : ℕ}
    {N δ β : ℝ} {a b ε : ℕ → ℝ} (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1/10)
    (hb : 0 < β) (hu : β < 1) (scale : b i = N^β)
    (s : ScaleData G w q g N δ β (a i) (b i) (ε i))
    (rank : graphNullity G = 1) (gr : graphNullity G < g)
    {e} (m : e ∈ cyclic G) (least : ∀ f ∈ cyclic G, w e ≤ w f) :
    Indexed G (G.deleteEdges {e}) w q a b ε i (i+1) e := by
  refine ⟨i,le_rfl,by omega,?_⟩
  by_cases h : w e ≤ b i
  · exact .inr (.inl h)
  obtain ⟨C,l,he⟩ := cyclic_iff.mp m
  have eq := unique_loop rank l
  rw [eq] at least
  have hi (f) (n : f ∈ C) : N^β < w f := by
    rw [← scale]
    exact (lt_of_not_ge h).trans_le (least _ n)
  have bound := loop_small (k:=⌈2/β⌉₊+1) hn hb (by linarith : -1 < δ)
    (by rw [Nat.add_sub_cancel]; linarith [(div_le_iff₀ hb).mp (Nat.le_ceil (2/β))]) w s.1 C l hi
  have sz : C.card ≤ size g β := by
    have z := lifted_size (d:=1) (v:=⌈2/β⌉₊) hb hu (by omega : 1 < g) (by omega)
    omega
  refine .inr (.inr ⟨C,he,l,?_,?_⟩)
  · intro f u n
    rw [edgeSet_deleteEdges]
    refine ⟨⟨?_,n⟩,least f u⟩
    exact (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp
      (cyclic_iff.mpr ⟨C,l,u⟩)).1
  have low : cycleMinWeight w C ⟨e,he⟩ = w e :=
    le_antisymm (Finset.inf'_le w he) (Finset.le_inf' _ w least)
  by_contra! bad
  exact s.2 ⟨C,l,⟨e,he⟩,by rw [low]; exact bad,.inl ⟨sz,by rw [scale]; exact hi⟩⟩
end Blocks
end
end CoulombR3.Section2.Reduction


