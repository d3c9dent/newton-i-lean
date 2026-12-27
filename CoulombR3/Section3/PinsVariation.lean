import CoulombR3.Section2.StampPath
import CoulombR3.Section3.PinsProjection
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 1200000

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "C" => ConnStampedSubgraph G (Fin m)


def restamp (H : G.Subgraph) (κ : Sym2 V → ℝ → Fin m) (t : Sym2 V → ℝ) :
    StampedSubgraph G (Fin m) :=
  ⟨H,fun e => if e ∈ H.edgeSet then some (κ e (t e)) else none,fun _ => by simp⟩

variable {X Y : StampedSubgraph G (Fin m)}
  {B : Finset (Sym2 V)} {M : ℕ}

lemma perturb_vertex (eq : X.sub = Y.sub) (q : Sym2 V → ℝ) (qn : ∀ e, 0 ≤ q e)
    (δ : ∀ e ∈ X.sub.edgeSet, |normStamp Y e - normStamp X e| ≤ q e) (i : V) :
    vertexVariation Y i ≤ vertexVariation X i + ∑ j ∈ subNhd X.sub i, q s(i,j) := by
  by_cases h : (subNhd (doublePrune X.sub) i).card = 2
  · obtain ⟨u,v,n,t⟩ := Finset.card_eq_two.mp h
    rw [vertexVariation_eq_pair Y n (by rwa [← eq]),vertexVariation_eq_pair X n t]
    have sub : ({u,v} : Finset V) ⊆ subNhd X.sub i := by
      rw [← t]
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(doublePrune_le _).2 (Finset.mem_filter.mp hj).2⟩
    have z := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j => q s(i,j)) sub
      (fun j _ _ => qn _)
    rw [Finset.sum_pair n] at z
    have a := abs_le.mp (δ s(i,u) (Finset.mem_filter.mp (sub (by simp))).2)
    have b := abs_le.mp (δ s(i,v) (Finset.mem_filter.mp (sub (by simp))).2)
    rw [abs_le]
    constructor <;> linarith [le_abs_self (normStamp X s(i,u)-normStamp X s(i,v)),
      neg_le_abs (normStamp X s(i,u)-normStamp X s(i,v))]
  have z : vertexVariation Y i = vertexVariation X i := by
    unfold vertexVariation
    rw [← eq]
    simp [h]
  rw [z]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => qn _)

lemma perturb (eq : X.sub = Y.sub) (q : Sym2 V → ℝ) (qn : ∀ e, 0 ≤ q e)
    (δ : ∀ e ∈ X.sub.edgeSet, |normStamp Y e - normStamp X e| ≤ q e) :
    stampVariation Y ≤ stampVariation X + 2 * ∑ e ∈ edgeFinset X, q e := by
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => perturb_vertex eq q qn δ i)
  rw [Finset.sum_add_distrib,sum_subNhd_eq_sum_edgeFinset X.sub (fun i j => q s(i,j))] at a
  apply a.trans
  apply add_le_add le_rfl
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  induction e using Sym2.ind with
  | _ i j =>
    change q s(i,j) + q s(j,i) ≤ 2*q s(i,j)
    rw [two_mul,Sym2.eq_swap]

lemma retain_u (eq : X.sub = Y.sub) (big : B.card ≤ M)
    (δ : ∀ e ∈ X.sub.edgeSet, e ∉ B → |normStamp Y e - normStamp X e| ≤ 1/(m:ℝ)) :
    stampVariation Y ≤ stampVariation X + 2*((M:ℝ)+edgeCount X/(m:ℝ)) := by
  let q := fun e => (if e ∈ B then (1:ℝ) else 0) + 1/(m:ℝ)
  have z : ∀ e, 0 ≤ q e := by intro e; unfold q; split <;> positivity
  have cost (e) (he : e ∈ X.sub.edgeSet) : |normStamp Y e - normStamp X e| ≤ q e := by
    by_cases b : e ∈ B
    · have t : |normStamp Y e - normStamp X e| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [normStamp_nonneg X e,normStamp_nonneg Y e,
          normStamp_le_one X e,normStamp_le_one Y e]
      exact t.trans (by simp [q,b])
    simpa [q,b] using δ e he b
  apply (perturb eq q z cost).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [q,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    mul_one,edgeCount_eq_card_edgeFinset,mul_one_div]
  apply add_le_add _ le_rfl
  exact_mod_cast (Finset.card_le_card (show (edgeFinset X).filter (· ∈ B) ⊆ B from
    fun _ h => (Finset.mem_filter.mp h).2)).trans big

end
end CoulombR3.Section3.Pins
