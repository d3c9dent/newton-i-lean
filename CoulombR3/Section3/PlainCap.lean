import CoulombR3.Section3.PlainCore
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
variable {H : G.Subgraph} {T : SimpleGraph H.verts}

lemma High.log (s : T ≤ H.coe) (a : T.IsAcyclic)
    (h : High H.coe T (w ∘ embedEdge H) M) (p : 0 < M)
    (b : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    negLogCap M w H =
      ∑ e ∈ edges H \ retained H T, max 0 (Real.log (w e / M)) := by
  let U := edges H \ retained H T
  rw [negLogCap_eq_integral _ p _ _ b]
  trans ∫ x in Ioi M, ∑ e ∈ U, (if x < w e then (1 : ℝ) else 0) / x
  · refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x l
    dsimp only
    rw [h.card s a l,← Finset.sum_div,Finset.sum_boole]
  rw [setIntegral_finset_sum_Ioi U _ M (fun e _ => integrableOn_indicator_inv_Ioi p)]
  exact Finset.sum_congr rfl fun e u => integral_indicator_inv_Ioi p
    (b e ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp u).1))

lemma cap_log {y : ℝ} (p : 0 < M) (b : 0 ≤ y) :
    Real.exp (-(max 0 (Real.log (y / M)))) * y = min y M := by
  by_cases q : y = 0
  · simp [q,p.le]
  have z := lt_of_le_of_ne b (Ne.symm q)
  rcases le_total y M with r|r
  · rw [max_eq_left (Real.log_nonpos (div_pos z p).le ((div_le_one p).mpr r)),
      neg_zero,Real.exp_zero,one_mul,min_eq_left r]
  rw [max_eq_right (Real.log_nonneg ((one_le_div p).mpr r)),Real.exp_neg,
    Real.exp_log (div_pos z p),inv_div,div_mul_cancel₀ _ q,min_eq_right r]

theorem High.product (s : T ≤ H.coe) (a : T.IsAcyclic)
    (h : High H.coe T (w ∘ embedEdge H) M) (p : 0 < M)
    (b : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    capFactor M w H * (∏ e ∈ edges H \ retained H T, w e) =
      ∏ e ∈ edges H \ retained H T, min (w e) M := by
  unfold capFactor
  rw [h.log s a p b,← Finset.sum_neg_distrib,Real.exp_sum,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e u => cap_log p
    (b e ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp u).1))

theorem High.cost (s : T ≤ H.coe) (a : T.IsAcyclic)
    (h : High H.coe T (w ∘ embedEdge H) (N^ζ)) (p : 0 < N)
    (b : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    capFactor (N^ζ) w H * (∏ e ∈ edges H \ retained H T, w e) ≤
      N^(ζ * ((edges H \ retained H T).card : ℝ)) :=
by
  rw [h.product s a (Real.rpow_pos_of_pos p _) b,Real.rpow_mul p.le,Real.rpow_natCast,
    ← Finset.prod_const]
  refine Finset.prod_le_prod₀ ?_ (fun _ _ => min_le_right _ _)
  intro e u
  exact le_min
    (b e ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp u).1))
    (Real.rpow_nonneg p.le _)

end
end CoulombR3.Section3.FirstEquality
