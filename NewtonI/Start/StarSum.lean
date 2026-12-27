import NewtonI.Start.StarPower
import NewtonI.Start.Fixed
import NewtonI.Start.RankSum

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Start
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start Reduction
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 1200
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V}

def pointed (m k : ℕ) (N M c B α : ℝ) (w : Sym2 V → ℝ) (J : Finset (Sym2 V))
    (D : G.Subgraph) :=
  selectionZ J D k (tilt29 N α 1)
    (fun H : Item G m => initialP M c B (Real.log N) w H)

lemma open_pointed (m k : ℕ) (N M c B α : ℝ) (w : Sym2 V → ℝ) (J : Finset (Sym2 V))
    (D : G.Subgraph) :
    pointed m k N M c B α w J D =
      ∑ H ∈ keep G m k J, if D ≤ H.1.sub then
        tilt29 N α 1 (stampedRank J H.1) * initialP M c B (Real.log N) w H else 0 := by
  unfold pointed selectionZ specifiedRankSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,keep,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro H _
  by_cases g : D ≤ H.1.sub
  · by_cases h : zeroTags H
    · simp only [h,g,true_and,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_range,
        Nat.lt_succ_iff,ite_true]
    have zero : initialP M c B (Real.log N) w H = 0 := by
      rw [initialP,weightP,initial_stamps,ite_eq_right h,mul_zero]
    simp [zero]
  simp [g]

def bill (u : Sym2 V → ℝ) (p : Record V k) := ∏ i ∈ mainEdges p, u i

lemma variable_price {T : Finset (Sym2 V)} (hm : e ∈ T)
    (hn : 1 ≤ N) (nn : ∀ i, 0 ≤ w i) (u : Sym2 V → ℝ)
    (le : ∀ i, premiumWeight N (w i) ≤ u i) (lt : t ≤ u e) (t₀ : 0 ≤ t) :
    t * (∏ i ∈ T.erase e, premiumWeight N (w i)) ≤ ∏ i ∈ T, u i := by
  have h : ∀ i, 0 ≤ premiumWeight N (w i) :=
    fun i => mul_nonneg (nn i) (by split <;> positivity)
  rw [←Finset.mul_prod_erase _ u hm]
  exact mul_le_mul lt (Finset.prod_le_prod₀ (fun i _ => h i) (fun i _ => le i))
    (Finset.prod_nonneg fun i _ => h i) (t₀.trans lt)

lemma bill_bound (m k : ℕ) (c B : ℝ) (hn : 1 ≤ N) (hz : ζ ≤ 1/100)
    (hs : 0 ≤ α) (hs' : α ≤ 1/100) (ha : 0 < A) (hb : heavy ≤ b)
    (hg : Good F N A b σ x) (hj : ∀ i ∈ J, N^heavy ≤ W F N A x i)
    {D : G.Subgraph} (ed : e ∈ D.edgeSet) (he : N^b ≤ W F N A x e)
    (u : Sym2 V → ℝ) (le : ∀ i, premiumWeight N (W F N A x i) ≤ u i)
    (lt : t ≤ u e) (t₀ : 0 ≤ t) :
    t * pointed m k N (N^ζ) c B α (W F N A x) J D ≤
      W F N A x e * ∑ p : Record V k, bill u p := by
  let w := W F N A x
  have nn := W_nn hn ha F x
  have pos (i : Sym2 V) : 0 ≤ u i :=
    (show 0 ≤ premiumWeight N (w i) from mul_nonneg (nn i) (by split <;> positivity)).trans (le i)
  have hp := zero_lt_one.trans_le hn
  rw [open_pointed,←Finset.sum_attach,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn (encodeGraph w) (encodeGraph_inj _).injOn
    (Finset.subset_univ _) ?_ ?_
  · intro H _
    split
    next hd =>
      have h := compulsory hg H.val.1.sub (Subgraph.edgeSet_mono hd ed) he
      have g := rank_costs hg H.val J (fun i _ => hj i)
      have a := fixed_power hn hz hs hs' nn _ _ g.1 (star_count w H.val J hj)
        h ((Real.rpow_le_rpow_of_exponent_le hn hb).trans he)
      have f := initialP_le (M:=N^ζ) (c:=c) (B:=B) (Real.log_nonneg hn) w nn H.val
      rw [ite_eq_left (Finset.mem_filter.mp H.2).2.1] at f
      have y := (mul_le_mul_of_nonneg_left f (show 0 ≤ tilt29 N α 1 (stampedRank J H.val.1)
        by unfold tilt29; positivity)).trans a
      refine (mul_le_mul_of_nonneg_left y t₀).trans ?_
      rw [bill,mainEdges_eq,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (variable_price h hn nn u le lt t₀) (nn e)
    rw [mul_zero]
    exact mul_nonneg (nn e) (Finset.prod_nonneg fun i _ => pos i)
  exact fun _ _ _ => mul_nonneg (nn e) (Finset.prod_nonneg fun i _ => pos i)

end
end NewtonI.Start
