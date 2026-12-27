import NewtonI.Start.Code
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartEncode.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


open Reduction
variable {b σ ζ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}

def keep (G : SimpleGraph V) (m k : ℕ) (J : Finset (Sym2 V)) :=
  Finset.univ.filter fun H : Item G m => zeroTags H ∧ stampedRank J H.1 ≤ k

variable {J : Finset (Sym2 V)}

def encodeGraph (w : Sym2 V → ℝ) (H : ↥(keep G m k J)) : Record V k :=
  ⟨_,treeOf w H.val,(record_exists w H.val J (Finset.mem_filter.mp H.2).2.2).choose⟩

theorem encodeGraph_inj (w : Sym2 V → ℝ) :
    Injective (encodeGraph (G:=G) (m:=m) (k:=k) (J:=J) w) := by
  intro H K eq
  have h := (Finset.mem_filter.mp H.2).2
  have g := (Finset.mem_filter.mp K.2).2
  have r (z : ↥(keep G m k J)) : recover (encodeGraph w z) = z.val.1.sub.edgeSet :=
    (record_exists w z.val J (Finset.mem_filter.mp z.2).2.2).choose_spec
  have sub : H.val.1.sub.edgeSet = K.val.1.sub.edgeSet :=
    (r H).symm.trans ((congrArg recover eq).trans (r K))
  have v : (kruskalForest w H.val.1.sub).verts = (kruskalForest w K.val.1.sub).verts :=
    congrArg Sigma.fst eq
  rw [show (kruskalForest w H.val.1.sub).verts = H.val.1.sub.verts from kruskalFold_verts ..,
    show (kruskalForest w K.val.1.sub).verts = K.val.1.sub.verts from kruskalFold_verts ..] at v
  refine Subtype.ext (only_eq H.val K.val h.1 g.1 (Subgraph.ext v ?_))
  funext i j
  exact propext (show s(i,j) ∈ H.val.1.sub.edgeSet ↔ s(i,j) ∈ K.val.1.sub.edgeSet by rw [sub])

def mainEdges (p : Record V k) : Finset (Sym2 V) :=
  p.2.1.val.edgeFinset.image (Sym2.map Subtype.val)

lemma mainEdges_eq (w : Sym2 V → ℝ) (H : ↥(keep G m k J)) :
    mainEdges (encodeGraph w H) = edges (kruskalForest w H.val.1.sub) := by
  let T := kruskalForest w H.val.1.sub
  change T.coe.edgeFinset.image (Sym2.map Subtype.val) = edges T
  ext e
  simp only [Finset.mem_image,SimpleGraph.mem_edgeFinset,edges,Set.Finite.mem_toFinset]
  exact Set.ext_iff.mp T.image_coe_edgeSet_coe e

def price (N : ℝ) (w : Sym2 V → ℝ) (p : Record V k) :=
  ∏ e ∈ mainEdges p, premiumWeight N (w e)

lemma price_nn (p : Record V k) (hn : 0 ≤ N) (nn : ∀ e, 0 ≤ w e) :
    0 ≤ price N w p :=
  Finset.prod_nonneg fun i _ => mul_nonneg (nn i) (by split <;> positivity)

theorem encode_paid {c : ℝ} (hn : 1 ≤ N) (hz : ζ ≤ 1/100) (hg : Good F N A b σ x)
    (ha : 0 < A) (hj : ∀ e ∈ J, N^heavy ≤ W F N A x e)
    (H : ↥(keep G m k J)) :
    N^((stampedRank J H.val.1:ℝ)/100) * initialP (N^ζ) c B (Real.log N) (W F N A x) H.val ≤
      price N (W F N A x) (encodeGraph (J:=J) (k:=k) (W F N A x) H) := by
  have nn : ∀ e, 0 ≤ W F N A x e := by
    intro e
    induction e using Sym2.ind with
    | _ u v => exact weight_nn hn ha F _
  have h := initialP_le (M:=N^ζ) (c:=c) (B:=B) (Real.log_nonneg hn)
    (W F N A x) nn H.val
  rw [ite_eq_left (Finset.mem_filter.mp H.2).2.1] at h
  rw [price,mainEdges_eq]
  have t := rank_costs hg H.val J (fun e _ => hj e)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (charge_tree hn hz nn _ _ t.1 t.2)

end
end NewtonI.Start
