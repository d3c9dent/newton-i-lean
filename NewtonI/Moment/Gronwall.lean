import NewtonI.Moment.Scalar

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Moment
noncomputable section
set_option maxHeartbeats 950000

open scoped Interval
variable {a b c t u E m : ℝ}

variable {X F : ℝ → ℝ}
namespace Load
variable (L H : Load a b) (d : Control L H E X F)
include d

lemma gronwall (ht : t ∈ Icc a b) :
    L.Y H X t ≤ E + ∫ u in a..t, L.W₂ H u * L.Y H X u := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simpa [Y,L.zero H d] using d.seed
  have hi : (∫ u in a..t, (t-u)*F u) ≤
      ∫ u in a..t, L.G H t*(L.W₂ H u * L.Y H X u) :=
    intervalIntegral.integral_mono_on ht.1 ((restrict d.int L.order ht).continuousOn_mul
      (by fun_prop)) ((restrict (L.Y_int H d) L.order ht).const_mul _)
        (fun _ hu => L.paid H d (Icc_subset_Icc_right ht.2 hu) hu.2)
  rw [intervalIntegral.integral_const_mul] at hi
  rw [Y,div_le_iff₀ ((sub_pos.mpr h).trans_le (L.G_min H ht.1)),mul_comm _ (L.G H t),mul_add]
  exact (d.duhamel _ ht).trans (add_le_add (mul_le_mul_of_nonneg_right (L.G_min H ht.1) d.seed) hi)

lemma normalized (ht : t ∈ Icc a b) : L.Y H X t ≤ E * Real.exp (L.loss H) := by
  have hn := add_nonneg d.seed (intervalIntegral.integral_nonneg (μ:=volume) L.order d.nn)
  have h := integral_gronwall L.order d.seed (L.W₂_int H) (fun _ => L.W₂_nn H)
    ⟨_,hn,fun _ => L.Y_bdd H d⟩ (L.Y_int H d) (fun _ => L.gronwall H d) t ht
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((budget (L.W₂_int H) (fun _ => L.W₂_nn H) ht).trans (L.W₂_total H))) d.seed)

lemma envelope (ht : t ∈ Icc a b) : F t ≤ L.W₂ H t * (L.P H * (E * Real.exp (L.loss H))) := by
  have he := H.total_bound L ht.1
  rw [H.G_flip,P,mul_comm H.size] at he
  have h₁ := mul_le_mul_of_nonneg_left (L.total_bound H ht.1) (L.nn t ht)
  have h₂ := mul_le_mul_of_nonneg_left he (H.nn t ht)
  have h₃ : (L.f t + H.f t)*L.G H t ≤ L.W₂ H t*L.P H := by
    unfold P W₂ W at *
    linarith only [h₁,h₂]
  apply (d.forcing _ ht).trans
  rw [L.recover H d ht,← mul_assoc (L.f t + H.f t),← mul_assoc (L.W₂ H t)]
  exact mul_le_mul h₃ (L.normalized H d ht) (L.Y_nn H d ht)
    (mul_nonneg (L.W₂_nn H ht) (L.price_pos H).le)

theorem accumulated : (∫ t in a..b, F t) ≤ L.P H * E * Real.exp (2*L.loss H) := by
  have hh := intervalIntegral.integral_mono_on L.order d.int
    ((L.W₂_int H).mul_const _) (fun _ ht => L.envelope H d ht)
  rw [intervalIntegral.integral_mul_const] at hh
  have hi : L.loss H ≤ Real.exp (L.loss H) := by linarith [Real.add_one_le_exp (L.loss H)]
  apply hh.trans
  apply (mul_le_mul_of_nonneg_right ((L.W₂_total H).trans hi)
    (mul_nonneg (L.price_pos H).le (mul_nonneg d.seed (Real.exp_pos _).le))).trans_eq
  rw [two_mul (L.loss H),Real.exp_add (L.loss H) (L.loss H)]
  ring

theorem combined : E + 2 * (∫ t in a..b, F t) ≤ 3*L.P H*E*Real.exp (2*L.loss H) := by
  have h₀ := one_le_mul_of_one_le_of_one_le (L.price_one H)
    (Real.one_le_exp_iff.mpr (show 0 ≤ 2*L.loss H by linarith [L.loss_pos H]))
  linarith only [L.accumulated H d,le_mul_of_one_le_left d.seed h₀]
end Load

end
end NewtonI.Moment
