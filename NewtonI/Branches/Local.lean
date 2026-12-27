import NewtonI.Branches.Sum
import NewtonI.Branches.Star
import NewtonI.Reduce.Trees

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open SimpleGraph Branches CoulombR3.Section2.Reduction
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

variable {S : Finset (Fin A.n)}
lemma star_product (hi : i ∉ S) :
    (∏ e ∈ (Set.toFinite (Branches.star hi).edgeSet).toFinset, R.eventW e) =
      ∏ j ∈ S, R.w i j := by
  rw [Branches.star,R.branch_weight,singles,Finset.prod_image Sum.inl_injective.injOn]
  rfl

theorem star_tree (h : R.smallTrees k d) (hi : i ∉ S) (hk : S.card ≤ k) :
    (∏ j ∈ S, R.w i j) ≤ R.N^(1+d) := by
  rw [← R.star_product hi]
  have ht := draw_tree (legal hi)
  exact h _ (Subgraph.connected_iff'.mpr ht.connected) ht.isAcyclic ((star_size hi).le.trans hk)

theorem stars_of_small (h : R.smallTrees k d) (hd : d ≤ 1) (hk : R.q.K ≤ k) :
    Mask.Star R.G.w R.q.K := by
  intro i S hi hs
  refine (R.star_tree h hi (hs.le.trans hk)).trans ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le R.one
  norm_num
  linarith

lemma at_vertex (hi : e.touch i) : ∃ j, ∃ h : i ≠ j, e = Edge.make h := by
  rcases hi with rfl|rfl
  · exact ⟨_,e.ne,(Edge.mk_eq e).symm⟩
  exact ⟨_,e.ne.symm,by rw [Edge.flip e.ne,Edge.mk_eq]⟩

lemma adjacent_of_small (h : R.smallTrees k d) (hd : d ≤ R.L.deltaStar) (hk : 2 ≤ k)
    (e f : Edge A.n) (he : R.G.adj e f) : R.G.w e*R.G.w f ≤ R.N^(1+R.L.deltaStar) := by
  obtain ⟨ne,i,hi,hf⟩ := Edge.adj_iff.mp (R.adj.mp he)
  obtain ⟨j,hj,eq⟩ := at_vertex hi
  obtain ⟨l,hl,eq'⟩ := at_vertex hf
  have nj : j ≠ l := by
    rintro rfl
    exact ne (eq.trans eq'.symm)
  have hc := R.star_tree h (show i ∉ ({j,l}:Finset (Fin A.n)) by simp [hj,hl])
    ((Finset.card_pair nj).le.trans hk)
  rw [Finset.prod_pair nj,w,w,Mask.value _ hj,Mask.value _ hl,← eq,← eq'] at hc
  exact hc.trans (Real.rpow_le_rpow_of_exponent_le R.one (by linarith))

theorem first_graph_tests (hp : 0 < R.P.s)
    (prior : ∀ t ∈ Ico 0 R.P.s, (R.earlier t).localClear)
    (h : R.smallTrees k d) (hd : d ≤ R.L.deltaStar) (hk : 2 ≤ k) :
    R.G.Tests R.L :=
  R.first_tests hp prior (R.adjacent_of_small h hd hk)

end
end NewtonI.Physical.Trial
