import CoulombR3.Section3.PlainCap
import CoulombR3.Section3.PlainNested
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}


open Reduction Reduction.Blocks
variable {H : G.Subgraph} {J : H.coe.Subgraph}

lemma mapped_le (J : H.coe.Subgraph) : J.map H.hom ≤ H := by
  constructor
  · rintro _ ⟨u,_,rfl⟩; exact u.2
  · rintro _ _ ⟨u,v,a,rfl,rfl⟩; exact J.adj_sub a

lemma mapped_edges (J : H.coe.Subgraph) :
    edges (J.map H.hom) = (edges J).image (embedEdge H) := by
  ext e
  simp only [edges,Finset.mem_image,Set.Finite.mem_toFinset,Subgraph.edgeSet_map]
  rfl

lemma mapped_rank (J : H.coe.Subgraph) (x : ℝ) :
    cycleRankAbove (w ∘ embedEdge H) J x = cycleRankAbove w (J.map H.hom) x := by
  let U := subgraphAbove (w ∘ embedEdge H) J x
  let D := subgraphAbove w (J.map H.hom) x
  let f : U.coe ≃g D.coe :=
    { toEquiv := Equiv.Set.image H.hom J.verts H.hom_injective
      map_rel_iff' := by
        intro i j
        change ((J.map H.hom).Adj (H.hom i.val) (H.hom j.val) ∧ x < w s(i.val.val,j.val.val)) ↔
          (J.Adj i.val j.val ∧ x < w s(i.val.val,j.val.val))
        apply and_congr_left'
        constructor
        · rintro ⟨a,b,h,u,v⟩
          exact H.hom_injective u ▸ H.hom_injective v ▸ h
        exact fun h => ⟨_,_,h,rfl,rfl⟩ }
  have set : D.edgeSet = embedEdge H '' U.edgeSet := by
    ext e
    simp only [D,U,mem_edgeSet_subgraphAbove_iff,Subgraph.edgeSet_map,Set.mem_image,comp_apply]
    constructor
    · rintro ⟨⟨a,h,rfl⟩,l⟩; exact ⟨a,⟨h,l⟩,rfl⟩
    rintro ⟨a,⟨h,l⟩,rfl⟩; exact ⟨⟨_,h,rfl⟩,l⟩
  change graphNullity U.coe = graphNullity D.coe
  unfold graphNullity
  rw [coe_edgeSet_ncard,coe_edgeSet_ncard,set,Set.ncard_image_of_injective _ (embed_inj H),
    Nat.card_congr f.toEquiv,Nat.card_congr f.connectedComponentEquiv]

lemma mapped_cap (J : H.coe.Subgraph) (p : 0 < M) (b : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    capFactor M (w ∘ embedEdge H) J = capFactor M w (J.map H.hom) := by
  have c : ∀ e ∈ (J.map H.hom).edgeSet, 0 ≤ w e :=
    fun e m => b _ (Subgraph.edgeSet_mono (mapped_le J) m)
  have d : ∀ e ∈ J.edgeSet, 0 ≤ (w ∘ embedEdge H) e := by
    intro e m
    apply c (embedEdge H e)
    rw [Subgraph.edgeSet_map]
    exact ⟨e,m,rfl⟩
  unfold capFactor
  rw [negLogCap_eq_integral _ p _ _ d,negLogCap_eq_integral _ p _ _ c]
  simp_rw [mapped_rank]
end
end CoulombR3.Section3.FirstEquality
