import NewtonI.Start.Heavy
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartAlgebra.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


def capped (M y : ℝ) := min 1 (M/y) * y

lemma capped_nonneg {M y : ℝ} (hm : 0 ≤ M) (hy : 0 ≤ y) : 0 ≤ capped M y :=
  mul_nonneg (le_min zero_le_one (div_nonneg hm hy)) hy

lemma capped_le {M y : ℝ} (hm : 0 ≤ M) (hy : 0 ≤ y) : capped M y ≤ M ∧ capped M y ≤ y := by
  constructor
  · rcases hy.eq_or_lt with h|h
    · simp [←h,capped,hm]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hy).trans (div_mul_cancel₀ _ h.ne').le
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hy).trans (one_mul _).le

lemma capped_product {ζ : ℝ} (hn : 1 ≤ N) (w : Sym2 V → ℝ)
    (nn : ∀ e, 0 ≤ w e) (S : Finset (Sym2 V)) :
    ∏ e ∈ S, capped (N^ζ) (w e) ≤
      N^(ζ * (peakSet w N S).card + heavy * (S.card - (peakSet w N S).card : ℕ)) := by
  have hp : 0 < N := by linarith
  let P := fun e => N ^ heavy ≤ w e
  have c : (S.filter (fun e => ¬ P e)).card = S.card - (peakSet w N S).card := by
    have eq := Finset.card_filter_add_card_filter_not (s:=S) P
    change _ = S.card - (S.filter P).card
    omega
  rw [Real.rpow_add hp,Real.rpow_mul_natCast hp.le,Real.rpow_mul_natCast hp.le,← c,
    ←Finset.prod_filter_mul_prod_filter_not S P]
  change _ ≤ (N^ζ) ^ (S.filter P).card * _
  rw [←Finset.prod_const,←Finset.prod_const]
  have pos (e) := capped_nonneg (by positivity : 0 ≤ N^ζ) (nn e)
  apply mul_le_mul _ _ (Finset.prod_nonneg (fun i _ => pos i)) (by positivity)
  · exact Finset.prod_le_prod₀ (fun i _ => pos i) (fun i _ =>
      (capped_le (by positivity) (nn i)).1)
  exact Finset.prod_le_prod₀ (fun i _ => pos i) (fun i hi =>
    (capped_le (by positivity) (nn i)).2.trans (le_of_not_ge (Finset.mem_filter.mp hi).2))

lemma paid_exponent (g h j l : ℕ) (ζ : ℝ) (hz : ζ ≤ 1/100)
    (hj : 2*j ≤ h) (hg : g ≤ 2*h+l) :
    (g:ℝ) / 100 + (ζ*j + heavy*l) ≤ premium * h := by
  have a : 2*(j:ℝ) ≤ h := by exact_mod_cast hj
  have b : (g:ℝ) ≤ 2*h+l := by exact_mod_cast hg
  unfold heavy premium
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]

end
end NewtonI.Start
