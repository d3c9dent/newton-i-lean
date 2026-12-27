import NewtonI.Start.Encode
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartRankSum.lean for the Newtonian initial density. -/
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

def Z (G : SimpleGraph V) (m : ℕ) (M c B L : ℝ) (w : Sym2 V → ℝ) (J : Finset (Sym2 V)) :=
  rankSum J (initialP (G:=G) (m:=m) M c B L w)

def totalZ (G : SimpleGraph V) (m k : ℕ) (N M c B L : ℝ)
    (w : Sym2 V → ℝ) (J : Finset (Sym2 V)) :=
  ∑ g ∈ Finset.range (k+1), N^((g:ℝ)/100) * Z G m M c B L w J g

lemma unpack_Z (G : SimpleGraph V) (m k : ℕ) (N M c B L : ℝ) (w : Sym2 V → ℝ)
    (J : Finset (Sym2 V)) :
    totalZ G m k N M c B L w J =
      ∑ H ∈ keep G m k J, N^((stampedRank J H.1:ℝ)/100) * initialP M c B L w H := by
  unfold totalZ Z rankSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,keep,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro H _
  by_cases h : zeroTags H
  · simp only [h,true_and,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_range,
      Nat.lt_succ_iff]
  have zero : initialP M c B L w H = 0 := by
    rw [initialP,weightP,initial_stamps,ite_eq_right h,mul_zero]
  simp [zero]

def envelope (k : ℕ) (N : ℝ) (w : Sym2 V → ℝ) := ∑ p : Record V k, price N w p

lemma W_nn (hn : 1 ≤ N) (ha : 0 < A) (F : NewtonBackground) (x : V → Pt) :
    ∀ e, 0 ≤ W F N A x e := by
  intro e
  induction e using Sym2.ind with
  | _ i j => exact weight_nn hn ha F _

theorem rank_envelope (G : SimpleGraph V) (m k : ℕ) (c B : ℝ)
    (hn : 1 ≤ N) (hz : ζ ≤ 1/100) (hg : Good F N A b σ x)
    (ha : 0 < A) (J : Finset (Sym2 V)) (hj : ∀ e ∈ J, N^heavy ≤ W F N A x e) :
    totalZ G m k N (N^ζ) c B (Real.log N) (W F N A x) J ≤ envelope k N (W F N A x) := by
  rw [unpack_Z,←Finset.sum_attach,envelope]
  refine Finset.sum_le_sum_of_injOn (encodeGraph (W F N A x)) (encodeGraph_inj _).injOn
    (Finset.subset_univ _) ?_ ?_
  · exact fun H _ => encode_paid hn hz hg ha hj H
  · exact fun p _ _ => price_nn p (by linarith) (W_nn hn ha F x)

end
end NewtonI.Start
