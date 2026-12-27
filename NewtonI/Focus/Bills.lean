import NewtonI.Focus.Cost

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Focus
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R S : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {k c d Z : ℝ} {l : PairId A.n}

variable {G : SimpleGraph (Fin A.n)} (D : G.Subgraph)

lemma label_inj : Set.InjOn R.label (Words.support D) := by
  have he : ∀ l ∈ Words.support D, key (R.label l) = l :=
    fun _ hl => edge_spec R.thre (G.not_isDiag_of_mem_edgeSet (D.edgeSet_subset
      (by simpa [Words.support] using hl)))
  intro l hl l' hl' hh
  exact (he l hl).symm.trans ((congrArg key hh).trans (he l' hl'))

lemma aggregate_sub (h : R.aggregate c d) :
    ∑ l ∈ Words.support D, R.penalty c (R.label l) ≤ d*Real.log R.N := by
  rw [← Finset.sum_image (f:=R.penalty c) (R.label_inj D)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun i _ _ => R.penalty_nn c i).trans h

theorem product_depth (h : R.aggregate c d) (g : S.aggregate c d) (hk : 0 ≤ k) :
    ∏ l ∈ Words.support D, R.depthBill S c k l ≤ R.N^(2*k*d) := by
  simp only [depthBill,← Real.exp_sum,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Real.rpow_def_of_pos R.nn]
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left (add_le_add (R.aggregate_sub D h)
    (S.aggregate_sub D g)) hk).trans_eq ?_
  change k*(d*Real.log R.N + d*Real.log R.N) = _
  ring

lemma pair_scale (s : R.Stopped) (v : S.Stopped) (hc : 2 ≤ c) (hk : 0 ≤ k)
    (hd : 2*(k+1)*R.q.df ≤ R.q.D) (hg : 2*(k+1)*S.q.df ≤ S.q.D) (l : PairId A.n) :
    (R.pairPlus S l)^k * R.secantScale S (R.label l) (S.label l) ≤
      ((1+c)^(k+1))^2 * R.depthBill S c (k+1) l := by
  have hp : 0 ≤ k+1 := by linarith
  have hh := R.pairPlus_one S l
  have hi := zero_lt_one.trans_le hh
  have hv := (R.G.extra (R.label l)).pos
  have hw := (S.G.extra (S.label l)).pos
  have hf := mul_le_mul (R.plus_price s hc hp hd (R.label l)) (S.plus_price v hc hp hg (S.label l))
    (div_nonneg (Real.rpow_nonneg (zero_le_one.trans (S.plus_one _)) _) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
  rw [div_mul_div_comm,← Real.sqrt_mul hv.le,← Real.mul_rpow (zero_le_one.trans
    (R.plus_one _)) (zero_le_one.trans (S.plus_one _)),mul_mul_mul_comm,← Real.exp_add,
    ← sq,← mul_add] at hf
  refine le_trans ?_ hf
  change _ * Real.sqrt (R.pairPlus S l / _) ≤ (R.pairPlus S l)^(k+1) / _
  rw [Real.sqrt_div hi.le,Real.rpow_add_one hi.ne',← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨hi.le,by nlinarith⟩) (Real.rpow_nonneg hi.le _)) (Real.sqrt_nonneg _)

end
end NewtonI.Physical.Trial
