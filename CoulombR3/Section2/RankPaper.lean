import CoulombR3.Section2.RankConsequences
namespace CoulombR3.Section2
universe u v
open scoped Classical
section
variable {V : Type u} {S : Type v} {G : SimpleGraph V}

/-- The manuscript requires the cover inequality only for hosts with an edge. -/
def PaperCover (Q : ConnStampedSubgraph G S → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (H : ConnStampedSubgraph G S) (p : ℕ)
    (J : ι → ConnStampedSubgraph G S), 1 ≤ edgeCount H.1 →
      1 ≤ p → IsExactCover H p J → Q H ^ p ≤ ∏ i, Q (J i)

variable [Fintype V] [Fintype S]
private theorem reduceCover (F : Finset (Sym2 V)) (W : ConnStampedSubgraph G S → ℝ)
    (hw : ∀ H, 0 ≤ W H) {D l : ℝ} (hc : PaperCover (penalizedWeight l W))
    (cut : 1 / D ≤ l ∨ ∀ H, D < (edgeCount H.1 : ℝ) → W H = 0) :
    ∃ U : ConnStampedSubgraph G S → ℝ, (∀ H, 0 ≤ U H) ∧
      SatisfiesExactCover (penalizedWeight l U) ∧
      (1 / D ≤ l ∨ ∀ H, D < (edgeCount H.1 : ℝ) → U H = 0) ∧
      ∀ j, 1 ≤ j → rankSum F U j = rankSum F W j := by
  classical
  let U := fun H : ConnStampedSubgraph G S => if 1 ≤ edgeCount H.1 then W H else 0
  have hn (H) : 0 ≤ U H := by unfold U; split; exact hw H; exact le_rfl
  refine ⟨U,hn,?_,cut.imp_right (fun h H he => by simp [U,h H he]),?_⟩
  · intro ι _ H p J hp cov
    by_cases he : 1 ≤ edgeCount H.1
    · have eq (i) : U (J i) = W (J i) := ite_eq_left (cov.2.1 i)
      have eq' : U H = W H := ite_eq_left he
      simp only [penalizedWeight,eq,eq']
      exact hc H p J he hp cov
    · have eq : U H = 0 := ite_eq_right he
      rw [penalizedWeight,eq,mul_zero,zero_pow (by omega : p ≠ 0)]
      exact Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (hn _)
  · intro j hj
    unfold rankSum
    apply Finset.sum_congr rfl
    intro H _
    by_cases he : 1 ≤ edgeCount H.1
    · simp [U,he]
    have hv : 0 < vertexCount H.1 := by
      rw [vertexCount_eq_natCard]
      have : Nonempty H.1.sub.verts := H.property.nonempty.to_subtype
      exact Nat.card_pos
    have hd : distinguishedCount F H.1 ≤ edgeCount H.1 :=
      Set.ncard_le_ncard Set.inter_subset_left
    have ne : stampedRank F H.1 ≠ j := by unfold stampedRank; omega
    simp [ne]
end

theorem rank_propagation_uniform_paper (R : ℕ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ {V : Type u} {S : Type v} [Fintype V] [Fintype S]
        {G : SimpleGraph V} (F : Finset (Sym2 V))
        (W : ConnStampedSubgraph G S → ℝ), (∀ H, 0 ≤ W H) →
      ∀ (K : ℕ), 1 ≤ K → 5 * K ≤ R →
        ∀ (D lam0 : ℝ), 1 ≤ D → 0 ≤ lam0 →
          PaperCover (penalizedWeight (G := G) (S := S) lam0 W) →
          (1 / D ≤ lam0 ∨
            ∀ H : ConnStampedSubgraph G S,
              D < (edgeCount (H : StampedSubgraph G S) : ℝ) → W H = 0) →
          ∀ (φ : ℕ → ℝ),
            (∀ j, K ≤ j → j ≤ R → 0 < φ j) →
            (∀ j k, K ≤ j → j ≤ k → k ≤ R → φ j ≤ φ k) →
            (∀ j k, K ≤ j → j ≤ k → k ≤ R →
              φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤
                φ j / (j : ℝ) ^ (1 / 3 : ℝ)) →
            C * Real.log (2 + D) ≤ φ K →
            (∀ j, K ≤ j → j < 5 * K → rankSum F W j ≤ Real.exp (-φ j)) →
            ∀ g, 5 * K ≤ g → g ≤ R →
              rankSum F W g ≤ Real.exp (-(1 + η) * φ g) := by
  obtain ⟨C,η,hC,hη,h⟩ := rank_propagation_uniform.{u,v} R
  refine ⟨C,η,hC,hη,?_⟩
  intro V S _ _ G F W hw K hk hr D l hd hl hc cut φ hp hm hq hs init g hg hgr
  obtain ⟨U,hu,cu,ct,eq⟩ := reduceCover F W hw hc cut
  rw [← eq g (by omega)]
  exact h F U hu K hk hr D l hd hl cu ct φ hp hm hq hs
    (fun j hj hj' => by rw [eq j (by omega)]; exact init j hj hj') g hg hgr

theorem rank_cube_uniform_paper (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} {S : Type v} [Fintype V] [Fintype S]
        {G : SimpleGraph V} (F : Finset (Sym2 V))
        (W : ConnStampedSubgraph G S → ℝ), (∀ H, 0 ≤ W H) →
      ∀ (K : ℕ), 1 ≤ K → 5 * K ≤ R →
        ∀ (D lam0 : ℝ), 1 ≤ D → 0 ≤ lam0 →
          PaperCover (penalizedWeight (G := G) (S := S) lam0 W) →
          (1 / D ≤ lam0 ∨
            ∀ H : ConnStampedSubgraph G S,
              D < (edgeCount (H : StampedSubgraph G S) : ℝ) → W H = 0) →
          ∀ (N a : ℝ), 1 < N → 0 < a →
          C * Real.log (2+D) ≤ a * Real.log N / ((5*K:ℕ):ℝ)^(1/3:ℝ) →
          (∀ j, K ≤ j → j < 5*K → rankSum F W j ≤ N ^ (-a)) →
          ∀ g, 5*K ≤ g → g ≤ R →
            rankSum F W g ≤ N ^ (-a * ((g:ℝ) / ((5*K:ℕ):ℝ)) ^ (1/3:ℝ)) := by
  obtain ⟨C,hC,h⟩ := rank_cube_uniform.{u,v} R
  refine ⟨C,hC,?_⟩
  intro V S _ _ G F W hw K hk hr D l hd hl hc cut N a hn ha hs init g hg hgr
  obtain ⟨U,hu,cu,ct,eq⟩ := reduceCover F W hw hc cut
  rw [← eq g (by omega)]
  exact h F U hu K hk hr D l hd hl cu ct N a hn ha hs
    (fun j hj hj' => by rw [eq j (by omega)]; exact init j hj hj') g hg hgr
namespace EdgeLabels
open scoped Sym2
variable {V S : Type*} {G : SimpleGraph V}
  (L : Sym2 V → Finset S) (W : ConnStampedSubgraph G S → ℝ)

def Legal (H : ConnStampedSubgraph G S) : Prop :=
  ∀ e l, H.1.stamp e = some l → l ∈ L e

noncomputable def weight (H : ConnStampedSubgraph G S) :=
  if Legal L H then W H else 0

theorem nonneg (hw : ∀ H, Legal L H → 0 ≤ W H) (H) : 0 ≤ weight L W H := by
  unfold weight
  split
  · exact hw _ ‹_›
  · exact le_rfl

theorem inherited {H J : ConnStampedSubgraph G S} (h : Legal L H) (le : J.1 ≤ H.1) :
    Legal L J := by
  intro e l he
  exact h e l ((le.2 e (by simp [he])).trans he)

theorem cover [Fintype V] [Fintype S] (hw : ∀ H, Legal L H → 0 ≤ W H) (lam : ℝ)
    (hc : ∀ {ι : Type} [Fintype ι] (H : ConnStampedSubgraph G S) (p : ℕ)
      (J : ι → ConnStampedSubgraph G S), Legal L H → 1 ≤ edgeCount H.1 →
      1 ≤ p → IsExactCover H p J →
      penalizedWeight lam W H ^ p ≤ ∏ i, penalizedWeight lam W (J i)) :
    PaperCover (penalizedWeight lam (weight L W)) := by
  intro ι _ H p J hE hp cov
  by_cases h : Legal L H
  · have eq (i) : weight L W (J i) = W (J i) := ite_eq_left (inherited L h (cov.1 i))
    have ee : weight L W H = W H := ite_eq_left h
    simp only [penalizedWeight,eq,ee]
    exact hc H p J h hE hp cov
  have ee : weight L W H = 0 := ite_eq_right h
  rw [penalizedWeight,ee,mul_zero,zero_pow (by omega : p ≠ 0)]
  exact Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (nonneg L W hw _)

variable [Fintype S] [DecidableEq V] [DecidableEq S]
theorem deletion (v : Sym2 V → ℝ)
    (hd : ∀ (J : ConnStampedSubgraph G S) (u w : V) (huv : G.Adj u w)
      (hu : u ∈ J.1.sub.verts) (hw : w ∈ J.1.sub.verts),
      Legal L J → s(u,w) ∉ J.1.sub.edgeSet →
      (∑ l ∈ L s(u,w), W (J.addEdge u w hu hw huv l)) ≤ v s(u,w) * W J) :
    DeletionHypothesis (weight L W) v := by
  intro J u w huv hu hw he
  let A := J.addEdge u w hu hw huv
  have iffL (l : S) : Legal L (A l) ↔ Legal L J ∧ l ∈ L s(u,w) := by
    have eq (e) : (A l).1.stamp e = Function.update J.1.stamp s(u,w) (some l) e := rfl
    constructor
    · intro h
      refine ⟨?_,h _ _ (by rw [eq,Function.update_self])⟩
      intro e i hi
      have hn : e ≠ s(u,w) := by
        rintro rfl
        exact he (StampedSubgraph.mem_edgeSet_of_stamp_eq_some hi)
      exact h e i (by rw [eq,Function.update_of_ne hn,hi])
    · rintro ⟨h,hl⟩ e i hi
      rw [eq] at hi
      by_cases hn : e = s(u,w)
      · subst e
        simp only [Function.update_self, Option.some.injEq] at hi
        exact hi ▸ hl
      rw [Function.update_of_ne hn] at hi
      exact h _ _ hi
  change (∑ l : S, weight L W (A l)) ≤ _
  by_cases h : Legal L J
  · have e : (∑ l : S, weight L W (A l)) = ∑ l ∈ L s(u,w), W (A l) := by
      simp only [weight,iffL,h,true_and,← Finset.sum_filter]
      simp
    rw [e,show weight L W J = W J from ite_eq_left h]
    exact hd J u w huv hu hw h he
  simp [weight,iffL,h]
end EdgeLabels
end CoulombR3.Section2




