import NewtonI.Bulk.Mask

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Bulk
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} {q : Settings} {n : ℕ} {t u p d U C D G L h ρ : ℝ}

lemma additive_bound {f : ℝ → ℝ} {s : ℝ} (hh : 0 < h) (hc : 0 ≤ C) (hf : f 0 = 0)
    (he : ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 t, t-u ≤ h → f t - f u ≤ C*h)
    (ht : t ∈ Icc 0 s) : f t ≤ C*(t+h) := by
  suffices ∀ n : ℕ, ∀ t ∈ Icc 0 s, t ≤ n*h → f t ≤ C*(t+h) from
    this ⌈t/h⌉₊ t ht ((div_le_iff₀ hh).mp (Nat.le_ceil _))
  intro n
  induction n with
  | zero =>
    intro t ht h
    rw [Nat.cast_zero,zero_mul] at h
    rw [le_antisymm h ht.1,hf,zero_add]
    exact mul_nonneg hc hh.le
  | succ n ih =>
    intro t ht he'
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at he'
    by_cases hsmall : t ≤ h
    · have h₁ := he t ht 0 (left_mem_Icc.mpr ht.1) (by linarith)
      rw [hf,sub_zero] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht.1) hc)
    · have hs : t-h ∈ Icc 0 t := ⟨by linarith,by linarith⟩
      have h₁ := he t ht _ hs (by linarith)
      have h₂ := ih (t-h) (Icc_subset_Icc_right ht.2 hs) (by linarith)
      linarith

lemma variation {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {s : ℝ}
    {m : ℝ → ℝ} (hn : ∀ t ∈ Icc 0 s, 0 ≤ m t)
    (hv : ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 t, ‖f t-f u‖ ≤ m t-m u) :
    eVariationOn f (Icc 0 s) ≤ ENNReal.ofReal (m s) := by
  unfold eVariationOn
  refine iSup_le fun ⟨n, v, hm, he⟩ => ?_
  have hstep : ∀ k, ‖f (v (k+1))-f (v k)‖ ≤ m (v (k+1))-m (v k) :=
    fun k => hv _ (he _) _ ⟨(he k).1,hm (Nat.le_succ k)⟩
  have hlast := hv s ⟨(he n).1.trans (he n).2,le_rfl⟩ _ (he n)
  have ht : m (v n) - m (v 0) ≤ m s := by
    linarith only [hn _ (he 0),(norm_nonneg _).trans hlast]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (m (v (k+1))-m (v k)) := by
      apply Finset.sum_le_sum
      intro k _
      rw [edist_dist,dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal (hstep k)
    _ = ENNReal.ofReal (m (v n)-m (v 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (norm_nonneg _).trans (hstep k)),
        Finset.sum_range_sub (fun k => m (v k))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ht


end
end NewtonI.Bulk
