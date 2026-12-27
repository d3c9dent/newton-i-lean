import NewtonI.Start.Mass
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartThreshold.lean for the Newtonian initial density. -/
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

lemma threshold_lower {K : ℕ} {δ : ℝ} (hk : 200 ≤ K) (hd : δ ≤ 1/10) (g : ℕ) :
    1 + δ ≤ rankThreshold K δ g + g / 100 := by
  have kp : (200:ℝ) ≤ K := by exact_mod_cast hk
  have p : (0:ℝ) < K := by linarith
  rw [rankThreshold]
  split
  next =>
    have t : (1+δ+1/20)*g / (K:ℝ) ≤ g/100 := by
      rw [div_le_iff₀ p]
      nlinarith [Nat.cast_nonneg (α:=ℝ) g]
    linarith
  next h =>
    have gk : (K:ℝ) ≤ g := by exact_mod_cast (by omega : K ≤ g)
    have gp : 0 < (g:ℝ) := by linarith
    have a := Real.log_le_sub_one_of_pos (div_pos gp p)
    have q : (g:ℝ) / K ≤ g := by
      rw [div_le_iff₀ p]
      nlinarith
    norm_num [rankXi]
    linarith

lemma rank_large {K : ℕ} {δ c M : ℝ} (hk : 200 ≤ K) (hd : δ ≤ 1/10)
    (hn : 1 ≤ N) (G : SimpleGraph V) (m : ℕ) (nn : ∀ e, 0 ≤ w e)
    (J : Finset (Sym2 V)) {g : ℕ} (r : g ≤ k)
    (hit : N^rankThreshold K δ g ≤ Z G m M c B L w J g) :
    N^(1+δ) ≤ totalZ G m k N M c B L w J := by
  have np : 0 < N := by linarith
  refine (Real.rpow_le_rpow_of_exponent_le hn (threshold_lower hk hd g)).trans ?_
  rw [Real.rpow_add np,mul_comm]
  refine (mul_le_mul_of_nonneg_left hit (by positivity : 0 ≤ N^((g:ℝ)/100))).trans ?_
  unfold totalZ
  apply Finset.single_le_sum _ (Finset.mem_range.mpr (Nat.lt_succ_of_le r))
  intro i _
  apply mul_nonneg (by positivity)
  unfold Z rankSum
  apply Finset.sum_nonneg
  intro H _
  split
  · exact ip_nn _ _ _ _ _ nn _
  · exact le_rfl

def largeSum (F : NewtonBackground) (n k : ℕ) (A δ : ℝ) :=
  {x : Fin n → Pt | (n:ℝ)^(1+δ) ≤ envelope k n (W F n A x)}

theorem markov (F : NewtonBackground) {δ : ℝ} (hn : 1 < (n:ℝ)) (hl : 1 ≤ Real.log n)
    (ha : 0 < A) (k : ℕ) (budget : 2 * labelRate k * boostFee F A ≤ Real.log n) :
    iid F (Fin n) (largeSum F n k A δ) ≤ ENNReal.ofReal (graphFee k * (n:ℝ)^(-δ)) := by
  have np : 0 < (n:ℝ) := by linarith
  let g := payKernel F hn hl ha
  let y := (n:ℝ)^(1+δ)
  have yp : 0 < y := by unfold y; positivity
  have sub : largeSum F n k A δ ⊆ {x | ENNReal.ofReal y ≤ cover g (Fin n) k x} := by
    intro x hx
    exact (ENNReal.ofReal_le_ofReal hx).trans (cover_eq hn hl ha x k).le
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr yp)
    ENNReal.ofReal_ne_top).mp
  refine (mul_le_mul_right (measure_mono sub) _).trans ?_
  refine (mul_meas_ge_le_lintegral (cover_meas g (Fin n) k) _).trans ?_
  refine (cover_mean F hn hl ha k budget).trans ?_
  rw [←ENNReal.ofReal_mul yp.le]
  unfold y
  apply ENNReal.ofReal_le_ofReal
  rw [←mul_assoc,mul_comm _ (graphFee k),mul_assoc,← Real.rpow_add np]
  norm_num

end
end NewtonI.Start
