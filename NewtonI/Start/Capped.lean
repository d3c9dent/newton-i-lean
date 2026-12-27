import NewtonI.Start.Rank
import NewtonI.Start.Algebra
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartCapped.lean for the Newtonian initial density. -/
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

def premiumWeight (N y : ℝ) := y * (if N^heavy ≤ y then N^premium else 1)

lemma boosted_product (hn : 1 ≤ N) (S : Finset (Sym2 V)) (w : Sym2 V → ℝ) :
    (∏ e ∈ S, premiumWeight N (w e)) =
    (∏ e ∈ S, w e) * N^(premium * (peakSet w N S).card) := by
  unfold premiumWeight
  rw [Finset.prod_mul_distrib,←Finset.prod_filter,Finset.prod_const,
    Real.rpow_mul_natCast (by linarith : 0 ≤ N)]
  rfl

lemma exact_cap {M : ℝ} (hM : 0 < M) (w : Sym2 V → ℝ) (nn : ∀ e, 0 ≤ w e)
    (H : G.Subgraph) :
    capFactor M w H * (∏ e ∈ edges H, w e) =
      (∏ e ∈ chords w H, capped M (w e)) * (∏ e ∈ edges (kruskalForest w H), w e) := by
  have sub := mono_edges (kruskalForest_le w H)
  have split : (∏ e ∈ chords w H, w e) * (∏ e ∈ edges (kruskalForest w H), w e) =
      ∏ e ∈ edges H, w e := Finset.prod_sdiff sub
  rw [←split,←mul_assoc]
  by_cases pos : ∀ e ∈ H.edgeSet, 0 < w e
  · have d : (Set.toFinite (H.edgeSet \ (kruskalForest w H).edgeSet)).toFinset =
        chords w H := by ext; simp [chords,edges]
    rw [capFactor_eq_prod M hM w H pos,d,←Finset.prod_mul_distrib]
    rfl
  push Not at pos
  obtain ⟨e,he,hz⟩ := pos
  have zero := le_antisymm hz (nn e)
  by_cases t : e ∈ edges (kruskalForest w H)
  · rw [Finset.prod_eq_zero t zero]; simp
  have c : e ∈ chords w H := Finset.mem_sdiff.mpr ⟨(Set.Finite.mem_toFinset _).mpr he,t⟩
  rw [Finset.prod_eq_zero c zero,Finset.prod_eq_zero (f:=fun e => capped M (w e)) c
    (by simp [capped,zero])]
  simp

theorem charge_tree (hn : 1 ≤ N) (hz : ζ ≤ 1/100) (nn : ∀ e, 0 ≤ w e)
    (H : G.Subgraph) (g : ℕ)
    (p : 2 * hot w N H ≤ boostCount w N H)
    (q : g ≤ 2 * boostCount w N H + cold w N H) :
    N^((g:ℝ)/100) * (capFactor (N^ζ) w H * ∏ e ∈ edges H, w e) ≤
      ∏ e ∈ edges (kruskalForest w H), premiumWeight N (w e) := by
  have hp : 0 < N := by linarith
  rw [exact_cap (by positivity) w nn,boosted_product hn,←mul_assoc,mul_comm _ (N^_)]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun i _ => nn i))
  refine (mul_le_mul_of_nonneg_left (capped_product (ζ:=ζ) hn w nn (chords w H))
    (by positivity : 0 ≤ N^((g:ℝ)/100))).trans ?_
  rw [←Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hn (paid_exponent _ _ _ _ ζ hz p q)

end
end NewtonI.Start
