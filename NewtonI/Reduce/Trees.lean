import NewtonI.Reduce.Ranks
import NewtonI.Fan.Present

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section2.Reduction
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

open SimpleGraph
variable {m : ℕ}

lemma on_tree (h : R.smallTrees k d) (hd : d ≤ 1) (T : SimpleGraph (Fin m))
    (φ : Fin m → Fin A.n) (hi : Injective φ) (ht : T.IsTree) (hm : m ≤ k+1) :
    weightTreeProduct R.w R.ws T φ ≤ R.N^(2:ℝ) := by
  let f : T →g Complete A.n := ⟨φ, fun h => hi.ne h.ne⟩
  let D := (⊤ : T.Subgraph).map f
  have ev : D.verts = φ '' Set.univ := by
    change φ '' (⊤ : T.Subgraph).verts = _
    rw [Subgraph.verts_top]
  have ee : D.edgeSet = Sym2.map φ '' T.edgeSet := by
    unfold D; rw [Subgraph.edgeSet_map,Subgraph.edgeSet_top]; rfl
  let g : T →g D.coe :=
    ⟨fun x => ⟨φ x,by rw [ev];exact ⟨x,mem_univ _,rfl⟩⟩,
      fun {x y} h => show D.Adj (φ x) (φ y) from ⟨x,y,h,rfl,rfl⟩⟩
  have surj : Surjective g := by
    rintro ⟨_,x,_,rfl⟩
    exact ⟨x,rfl⟩
  have hD := ht.connected.map g surj
  have ne : D.edgeSet.ncard = T.edgeSet.ncard := by
    rw [ee,Set.ncard_image_of_injective _ (Sym2.map.injective hi)]
  have nv : D.verts.ncard = m := by rw [ev,Set.ncard_image_of_injective _ hi]; simp
  have hc := ht.ncard_edgeSet_add_one
  rw [Nat.card_fin] at hc
  have tree : D.coe.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨hD,?_⟩
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,coe_edgeSet_ncard,nv,ne,hc]
  have eq : (Set.toFinite D.edgeSet).toFinset = T.edgeFinset.image (Sym2.map φ) := by
    ext e
    simp [ee]
  apply le_trans _ ((h D (Subgraph.connected_iff'.mpr hD) tree.isAcyclic (by omega)).trans
    (Real.rpow_le_rpow_of_exponent_le R.one (by linarith : 1+d ≤ 2)))
  rw [eq,Finset.prod_image (Sym2.map.injective hi).injOn,weightTreeProduct]
  apply le_of_eq
  refine Finset.prod_congr rfl ?_
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hy : T.Adj x y := by simpa using he
    exact (R.event_pair (hi.ne hy.ne)).symm

theorem trees_of_small (h : R.smallTrees k d) (hd : d ≤ 1) {β : ℝ} (hs : bulkK0 β ≤ k) :
    R.trees β :=
  fun T φ hi ht _ => R.on_tree h hd T φ hi ht (by omega)

theorem fan_of_small (h : R.smallTrees k d) (hd : d ≤ 1) (hs : 302*m0 ≤ k) :
    FanExtendedTree R.w R.ws (R.N^(2:ℝ)) :=
  fun _ hm T φ hi ht => R.on_tree h hd T φ hi ht (by omega)

end
end NewtonI.Physical.Trial
