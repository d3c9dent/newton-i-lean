import NewtonI.Selection.Families

/- Modified from CoulombR3.Section2.DominantArms.arm_fiber29.
The binary estimate needs the exact dependence on the number of leaves,
without the cut at twice log N. -/
open Filter SimpleGraph Set
open scoped Classical
namespace NewtonI.Branches
open CoulombR3.Section2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "C" => ConnStampedSubgraph G (Fin m)

set_option maxHeartbeats 1800000
lemma radius_two_sum {M c B N : ℝ} (hm : 0 < M)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (wl : Sym2 V → Fin m → ℝ)
    (hw' : ∀ e l, 0 ≤ wl e l) (hs : ∀ e, ∑ l, wl e l = w e)
    (D : G.Subgraph) (hD_conn : D.Connected) (ha : D.coe.IsAcyclic)
    (z : D.verts) (depth : ∀ v, D.coe.dist z v ≤ 2) :
    ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, w e ≤ Real.exp (((D.edgeSet.ncard:ℝ)^2)/(c^2*Real.log N)) *
      ∑ X : C with X.1.sub = D, weightP M c B (Real.log N) w wl X := by
  let ED : Finset (Sym2 V) := (Set.toFinite D.edgeSet).toFinset
  let mkSt : (ED → Fin m) → ConnStampedSubgraph G (Fin m) := fun σ =>
    ⟨{ sub := D
       stamp := fun e => if h : e ∈ ED then some (σ ⟨e, h⟩) else none
       stamp_support := fun e => by
         by_cases h : e ∈ ED
         · simp only [h, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
           exact (Set.Finite.mem_toFinset _).mp h
         · simp only [h, ↓reduceDIte, ne_eq, not_true_eq_false, false_iff]
           exact fun hm => h ((Set.Finite.mem_toFinset _).mpr hm) },
     hD_conn⟩
  have hmk_inj : Function.Injective mkSt := by
    intro σ₁ σ₂ hEq
    funext ⟨e, he⟩
    have hst := congrArg (fun H : ConnStampedSubgraph G (Fin m) => H.1.stamp e) hEq
    simp only [mkSt, he, ↓reduceDIte, Option.some.injEq] at hst
    exact hst

  let W : C → ℝ := weightP M c B (Real.log N) w wl
  have hflat (σ : ED → Fin m) : flat29 (mkSt σ) :=
    ⟨ha,variation_depth_two (mkSt σ).1 ⟨hD_conn.coe,ha⟩ z depth⟩
  have hi : ∑ σ, W (mkSt σ) ≤ ∑ X : C with X.1.sub = D, W X := by
    rw [← Finset.sum_image (f:=W) (g:=mkSt) (fun _ _ _ _ h => hmk_inj h)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro X hx
      obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact fun X _ _ => weightP_nonneg _ _ _ _ _ _ hw' X
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (Real.exp_nonneg _))
  rw [← sum_stampings_edgeWeightProd w wl hs D,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  have prod : edgeWeightProd wl (mkSt σ).1 = ∏ e : ED, wl e.1 (σ e) := by
    unfold edgeWeightProd
    change (∏ e ∈ ED, _) = _
    rw [← Finset.prod_coe_sort ED]
    apply Finset.prod_congr rfl
    intro e _
    simp [mkSt,e.2]
  have pen : penaltyS c B (Real.log N) (mkSt σ).1 =
      (D.edgeSet.ncard:ℝ)^2/(c^2*Real.log N) := by
    rw [penaltyS,(hflat σ).2]
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero]
    rfl
  have cap : capFactor M w (mkSt σ).1.sub = 1 :=
    capFactor_eq_one_of_isAcyclic hm w D ha (fun e _ => hw e)
  unfold W weightP
  rw [cap,mul_one,prod,← mul_assoc,pen,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

end NewtonI.Branches
