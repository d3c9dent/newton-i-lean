import NewtonI.Binary.Matching
import NewtonI.TV.Proposition

/-! The first four costs of (initialloss), counted simultaneously.
In the small-kappa range these exclusions cost O(N^(-3κ/2)).
The further exclusions involving tests and graph constraints are separate. -/
open MeasureTheory Set Metric Function Filter
open scoped Topology ENNReal
open CoulombR3.Section1
namespace NewtonI
open Particles Binary
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
variable {n : ℕ} {b κ T : ℝ}

lemma scale_conditions (hκ : 0 < κ) (hκ' : κ < 1/3) : ∀ᶠ n : ℕ in atTop,
    0 < n ∧ 2 ≤ (n:ℝ)^κ ∧ Pair.scale n * (n:ℝ)^κ < 1 := by
  filter_upwards [eventually_gt_atTop 1,
    ((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)]
    with n hn hp
  have h : (1:ℝ) < n := by exact_mod_cast hn
  refine ⟨by omega,hp,?_⟩
  rw [Pair.scale,← Real.rpow_add (by positivity : 0 < (n:ℝ))]
  exact Real.rpow_lt_one_of_one_lt_of_neg h (by linarith)

namespace VP.Picard.Initial
variable (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)

def firstGood (hn : 0 < n) (hb : 0 < b) :=
  Pair.start n b ∩ I.binaryGood ht hT hn hb ∩ matching n b

def firstCost := 2*I.startConst + I.binaryCost (I.ref ht hT) + I.matchingCost

lemma firstCost_pos : 0 < I.firstCost ht hT := by
  have := I.startConst_pos
  have := I.binaryCost_nn (I.ref ht hT)
  unfold firstCost matchingCost; positivity

theorem first_probability (hn : 0 < n) (hb : 2 ≤ b) (hs : Pair.scale n*b < 1) :
    (I.iid n).real (I.firstGood ht hT hn (by linarith : 0 < b))ᶜ ≤
      I.startConst * ((n:ℝ)⁻¹ + ((Real.sqrt b)^3)⁻¹) +
      I.binaryCost (I.ref ht hT) / b^18 + I.matchingCost * b^12 / n := by
  have hp : 0 < b := by linarith
  rw [firstGood,compl_inter,compl_inter]
  apply (measureReal_union_le _ _).trans
  apply add_le_add _ (I.matching_probability hn hp hs)
  exact (measureReal_union_le _ _).trans
    (add_le_add (I.initial_separation hn hp) (I.lemma_binaryvolume ht hT hn hb hs).2.2.1)

theorem first_rate (hn : 0 < n) (hκ : 0 < κ) (hκ' : κ ≤ 2/27)
    (hb : 2 ≤ (n:ℝ)^κ) (hs : Pair.scale n*(n:ℝ)^κ < 1) :
    (I.iid n).real (I.firstGood ht hT hn (by positivity : 0 < (n:ℝ)^κ))ᶜ ≤
      polynomial (I.firstCost ht hT) (3*κ/2) n := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hp : 0 < (n:ℝ) := by positivity
  let R := (n:ℝ)^(-(3*κ/2))
  have he : (n:ℝ)⁻¹ ≤ R := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h (by linarith)
  have hc : I.startConst * ((n:ℝ)⁻¹ + (n:ℝ)^(-(3*κ/2))) ≤ 2*I.startConst * R := by
    linarith [mul_le_mul_of_nonneg_left he I.startConst_pos.le]
  have hd : I.binaryCost (I.ref ht hT) / ((n:ℝ)^κ)^18 ≤ I.binaryCost (I.ref ht hT)*R := by
    rw [div_eq_mul_inv,← Real.rpow_mul_natCast hp.le,← Real.rpow_neg hp.le]
    apply mul_le_mul_of_nonneg_left _ (I.binaryCost_nn _)
    apply Real.rpow_le_rpow_of_exponent_le h
    push_cast; linarith
  have hm : I.matchingCost * ((n:ℝ)^κ)^12 / n ≤ I.matchingCost*R := by
    rw [div_eq_mul_inv,mul_assoc,← Real.rpow_mul_natCast hp.le,← Real.rpow_neg_one,
      ← Real.rpow_add hp]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le h
    push_cast; linarith
  rw [firstGood,compl_inter,compl_inter,polynomial,firstCost,add_mul,add_mul]
  apply (measureReal_union_le _ _).trans
  apply add_le_add _ ((I.matching_probability hn (by positivity) hs).trans hm)
  exact (measureReal_union_le _ _).trans (add_le_add ((I.start_probability hn).trans hc)
    ((I.lemma_binaryvolume ht hT hn hb hs).2.2.1.trans hd))

/-- Simultaneous estimates on the original, unconditioned product space. -/
theorem first_exclusions (hκ : 0 < κ) (hκ' : κ ≤ 2/27) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
    let b := (n:ℝ)^κ
    let hp : 0 < b := by unfold b; positivity
    let D := I.comparison ht hT hn hp
    let G := I.firstGood ht hT hn hp
    MeasurableSet G ∧ SymmetricEvent G ∧
    (I.iid n).real Gᶜ ≤ polynomial (I.firstCost ht hT) (3*κ/2) n ∧
    ∀ z ∈ G, z ∈ I.valid n ∧ z ∈ matching n b ∧ z ∈ Pair.start n b ∧
      ∀ i j, i ≠ j → binary b z i j → Survives D n b I.supportBound (select i j z) := by
  filter_upwards [scale_conditions hκ (by linarith)] with n hn
  intro hn' b hp D G
  obtain ⟨h1,h2,_,h3⟩ := I.lemma_binaryvolume ht hT hn' hn.2.1 hn.2.2
  exact ⟨((Pair.start_meas n b).inter h1).inter (matching_meas n b),
    ((Pair.start_symmetric n b).inter h2).inter (matching_symm n b),
    I.first_rate ht hT hn' hκ hκ' hn.2.1 hn.2.2,
    fun x hx => ⟨hx.1.2.1,hx.2,hx.1.1,h3 x hx.1.2⟩⟩

end VP.Picard.Initial
end
end NewtonI
