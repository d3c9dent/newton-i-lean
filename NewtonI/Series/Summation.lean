import NewtonI.Series.Lists

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Series
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3500
variable {ι : Type*} {k m : ℕ} {S : Finset ι} {w : ι → ℝ} {N c L ξ z : ℝ}

open Dress
variable {I : Type} {U : Finset I} {W : I → ℝ} {T : ℝ}
lemma Sizes.combine (h : Sizes N c ξ) (hz : Admits c ξ z)
    (nw : ∀ i, 0 ≤ W i) (st : Star W U N c ξ)
    (D : U → Charge 0 T) (hm : ∀ i, (D i).m = z*Real.log N*W i.val) :
    Majorized T (rate N ξ) (headBound N ξ) (massBound N ξ) (total D) := by
  have hn := Real.log_pos (show 1 < N by linarith [h.n])
  have hx := h.x
  have hp := hz.1
  refine ⟨U,inferInstance,D,fun _ _ => le_rfl,?_,?_⟩
  · refine le_trans ?_ (h.product nw st (by positivity) hz.2.1)
    rw [← Finset.prod_coe_sort U]
    apply le_of_eq
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [hm,rate]
    field_simp
    ring
  · have he : sumMass D = z*Real.log N*(∑ i ∈ U, W i) := by
      rw [sumMass,← Finset.sum_coe_sort U,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hm i)
    rw [he]
    refine (mul_le_mul_of_nonneg_left (h.sum st) (by positivity : 0 ≤ z*Real.log N)).trans ?_
    calc
      _ = z*Real.exp (4/c) * (Real.log N * N^ξ) := by ring
      _ ≤ massBound N ξ := mul_le_of_le_one_left (mul_nonneg hn.le (zero_le_one.trans h.large)) hz.2.2

lemma Sizes.combine_four {p q f g : ℝ → ℝ} (h : Sizes N c ξ)
    (hp : Majorized T (rate N ξ) (headBound N ξ) (massBound N ξ) p)
    (hq : Majorized T (rate N ξ) (headBound N ξ) (massBound N ξ) q)
    (hf : Majorized T (rate N ξ) (headBound N ξ) (massBound N ξ) f)
    (hg : Majorized T (rate N ξ) (headBound N ξ) (massBound N ξ) g) :
    Majorized T (rate N ξ) ((headBound N ξ)^4) (4*massBound N ξ)
      (fun u => p u + q u + (f u + g u)) := by
  convert Majorized.add h.rate_pos (Majorized.add h.rate_pos hp hq)
    (Majorized.add h.rate_pos hf hg) using 1 <;> ring

end
end NewtonI.Series
