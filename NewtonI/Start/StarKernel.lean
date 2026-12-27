import NewtonI.Start.StarLaw
import NewtonI.Start.StarSum
import NewtonI.Start.Threshold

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

def augmented (F : NewtonBackground) (N A R t : ℝ) (x : V → Pt) :=
  pairs (withStar F N A R t) (withStar_neg F N A R t) x

def bump (R t : ℝ) (x : V → Pt) := pairs (surplus R t) (surplus_n R t) x

lemma augmented_eq (F : NewtonBackground) (N A R t : ℝ) (x : V → Pt) (i : Sym2 V) :
    augmented F N A R t x i = premiumWeight N (W F N A x i) + bump R t x i := by
  induction i using Sym2.ind with | _ j k => rfl

def stars (F : NewtonBackground) (N A R t : ℝ) (k : ℕ) (x : V → Pt) :=
  ∑ p : Record V k, bill (augmented F N A R t x) p

lemma star_cover (hn : 1 < N) (hl : 1 ≤ Real.log N) (ha : 0 < A)
    (hR : 0 ≤ R) (ht : 0 ≤ t) (x : V → Pt) (k : ℕ) :
    ENNReal.ofReal (stars F N A R t k x) = cover (starKernel F hn hl ha hR ht) V k x := by
  have g (e : Sym2 V) : 0 ≤ augmented F N A R t x e := by
    induction e using Sym2.ind with | _ i j => exact withStar_nn F hn.le ha ht _
  have nn (p : Record V k) : 0 ≤ bill (augmented F N A R t x) p :=
    Finset.prod_nonneg (fun i _ => g i)
  rw [stars,ENNReal.ofReal_sum_of_nonneg (fun p _ => nn p)]
  apply Finset.sum_congr rfl
  intro p _
  rw [bill,ENNReal.ofReal_prod_of_nonneg,mainEdges,
    Finset.prod_image (Sym2.map.injective Subtype.val_injective).injOn]
  · apply Finset.prod_congr rfl
    intro e _
    induction e using Sym2.ind with | _ i j => rfl
  exact fun i _ => g i

lemma star_mean (F : NewtonBackground) (hn : 1 < (n:ℝ)) (hl : 1 ≤ Real.log n)
    (ha : 0 < A) (hR : 0 ≤ R) (ht : 0 ≤ t) (k : ℕ)
    (budget : 2 * labelRate k * (boostFee F A+1) ≤ Real.log n)
    (small : allowance F R t ≤ 1 / (n*Real.log n)) :
    (∫⁻ x, cover (starKernel F hn hl ha hR ht) (Fin n) k x ∂iid F (Fin n)) ≤
      ENNReal.ofReal (graphFee k * n) := by
  let P := (boostFee F A+1) / (n*Real.log n)
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < Real.log n := by linarith
  obtain ⟨a,b⟩ := pay_nn F ha
  have hp : 0 ≤ P := by unfold P boostFee; positivity
  have z : labelRate k * n * P ≤ 1/2 := by
    unfold P
    field_simp
    linarith
  have t₁ := count_records (Fin n) k hp
  rw [Fintype.card_fin] at t₁
  have h := t₁.trans (vertex_series n k hn.le hp z)
  refine (cover_bound (starKernel F hn hl ha hR ht) (Fin n) k).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg hp _)]
  apply Finset.sum_le_sum
  intro p _
  rw [ENNReal.ofReal_pow hp]
  apply pow_le_pow_left'
  unfold P
  rw [add_div,ENNReal.ofReal_add (by unfold boostFee; positivity) (by positivity)]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal small)

def starEvent (F : NewtonBackground) (n k : ℕ) (A R t δ : ℝ) :=
  {x : Fin n → Pt | (n:ℝ)^(1+δ) ≤ stars F n A R t k x}

theorem star_markov (F : NewtonBackground) (hn : 1 < (n:ℝ)) (hl : 1 ≤ Real.log n)
    (ha : 0 < A) (hR : 0 ≤ R) (ht : 0 ≤ t) (k : ℕ)
    (budget : 2 * labelRate k * (boostFee F A+1) ≤ Real.log n)
    (small : allowance F R t ≤ 1 / (n*Real.log n)) :
    iid F (Fin n) (starEvent F n k A R t δ) ≤ ENNReal.ofReal (graphFee k * (n:ℝ)^(-δ)) := by
  have np : 0 < (n:ℝ) := by linarith
  let g := starKernel F hn hl ha hR ht
  let y := (n:ℝ)^(1+δ)
  have yp : 0 < y := by unfold y; positivity
  have sub : starEvent F n k A R t δ ⊆ {x | ENNReal.ofReal y ≤ cover g (Fin n) k x} :=
    fun x h => (ENNReal.ofReal_le_ofReal h).trans (star_cover hn hl ha hR ht x k).le
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr yp)
    ENNReal.ofReal_ne_top).mp
  refine (mul_le_mul_right (measure_mono sub) _).trans ?_
  refine (mul_meas_ge_le_lintegral (cover_meas g (Fin n) k) _).trans ?_
  refine (star_mean F hn hl ha hR ht k budget small).trans ?_
  rw [←ENNReal.ofReal_mul yp.le]
  unfold y
  apply ENNReal.ofReal_le_ofReal
  rw [←mul_assoc,mul_comm _ (graphFee k),mul_assoc,← Real.rpow_add np]
  norm_num

end
end NewtonI.Start

