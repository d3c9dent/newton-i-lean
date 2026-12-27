import NewtonI.Pair.Separation
import NewtonI.Laws.Exchange

/-! Newton-I (startsep). Simultaneous estimates under the initial
product law. No independence is used on an evolved configuration. -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {b : ℝ}

namespace Pair

def start (n : ℕ) (b : ℝ) : Set (State n) :=
  {x | ∀ i j, i ≠ j → x i - x j ∉ exceptional n b}

theorem start_meas (n : ℕ) (b : ℝ) : MeasurableSet (start n b) := by
  have he : start n b = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j),
      (fun x : State n => x i - x j) ⁻¹' (exceptional n b)ᶜ := by
    ext x; simp only [start,mem_ofPred_eq,mem_iInter,mem_preimage,mem_compl_iff]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
    fun _ => ((measurable_pi_apply i).sub (measurable_pi_apply j)) (exceptional_meas n b).compl

theorem start_symmetric (n : ℕ) (b : ℝ) : SymmetricEvent (start n b) := by
  have hp (x : State n) (σ : Perm n) (hx : x ∈ start n b) : permute σ x ∈ start n b :=
    fun i j hij => hx _ _ (σ.injective.ne hij)
  intro σ x
  exact ⟨fun h => permute_inv σ x ▸ hp _ σ.symm h,hp _ σ⟩

theorem start_iff (x : State n) (b : ℝ) :
    x ∈ start n b ↔ ∀ i j, i ≠ j →
      (n:ℝ)⁻¹ < radius x i j ∧ (¬ binary b x i j →
        Real.sqrt b < n * radius x i j * (speedScale x i j)^2) := by
  change (∀ i j, i ≠ j → ¬ (radius x i j ≤ (n:ℝ)⁻¹ ∨
    scale n*b < speedScale x i j ∧ n*radius x i j*(speedScale x i j)^2 ≤ Real.sqrt b)) ↔ _
  simp only [not_or,not_le,not_and,binary]

lemma start_safe {x : State n} (hx : x ∈ start n b) : x ∈ safe (n:=(n)) (n:ℝ)⁻¹ :=
  fun i j h => ((start_iff x b).mp hx i j h).1

lemma scale_le_one (hn : 0 < n) : scale n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ n from hn)) (by norm_num)

lemma scale_le_q (hn : 0 < n) {y : R3} (hy : 0 < ‖y‖) (v : R3) :
    scale n ≤ q n y v := by
  have hs := scale_pos hn
  refine le_min (scale_le_one hn) ?_
  rcases le_total (scale n) ‖y‖ with h | h
  · exact h.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  apply le_add_of_nonneg_of_le (by positivity)
  apply (Real.le_sqrt hs.le (by positivity)).mpr
  rw [← one_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ scale n ^ 2 * (n * scale n) := by gcongr
    _ = 1 := by rw [← scale_norm hn]; ring

end Pair

namespace VP.Picard.Initial
variable (I : Initial)

def startConst := I.F * Pair.sepCost (1 + 2*I.V₀)
theorem startConst_pos : 0 < I.startConst := by
  have := I.V_nn
  exact mul_pos I.F_pos (Pair.sepCost_pos (by positivity))

lemma pair_exclusion (hn : 0 < n) (hb : 0 < b) {i j : Fin n} (hij : i ≠ j) :
    (I.iid n).real {x | x i - x j ∈ Pair.exceptional n b} ≤
      I.startConst * ((n:ℝ)⁻¹ + ((Real.sqrt b)^3)⁻¹) / (n:ℝ)^2 := by
  let C := 1 + 2*I.V₀
  have hc : 1 ≤ C := by unfold C; linarith [I.V_nn]
  have hc' := I.startConst_pos
  have hm : I.iid n {x | x i - x j ∈ Pair.exceptional n b} ≤
      I.iid n {x | x i - x j ∈ Pair.smallSet n b C} := by
    apply measure_mono_ae
    filter_upwards [I.iid_positive n] with x hx h
    apply Pair.exceptional_subset hn hb hc _ h
    rw [Prod.snd_sub]
    apply (norm_sub_le _ _).trans
    unfold C
    linarith [I.speed_le (x i) (hx i).ne',I.speed_le (x j) (hx j).ne']
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  apply hm.trans
  apply (I.difference_bound hij (Pair.smallSet_meas n b C)).trans
  apply (mul_le_mul_right (Pair.smallSet_volume hn hb hc) (ENNReal.ofReal I.F)).trans
  rw [← ENNReal.ofReal_mul I.F_pos.le]
  apply le_of_eq
  congr 1
  change I.F * _ = I.F * Pair.sepCost C * _ / _
  ring

/-- The simultaneous exclusion in (startsep), with its two explicit costs. -/
theorem initial_separation (hn : 0 < n) (hb : 0 < b) :
    (I.iid n).real (Pair.start n b)ᶜ ≤
      I.startConst * ((n:ℝ)⁻¹ + ((Real.sqrt b)^3)⁻¹) := by
  let A (i j : Fin n) := {x : State n | x i - x j ∈ Pair.exceptional n b}
  have he : (Pair.start n b)ᶜ = {x | ∃ i j, i ≠ j ∧ x ∈ A i j} := by
    ext x
    simp [Pair.start,A]
  have h := I.startConst_pos
  rw [he]
  apply (I.union_pairs (A:=A) _ (fun _ _ hij => I.pair_exclusion hn hb hij)).trans
  · rw [mul_div_cancel₀ _ (by positivity)]
  · positivity

theorem start_probability (hn : 0 < n) {κ : ℝ} :
    (I.iid n).real (Pair.start n ((n:ℝ)^κ))ᶜ ≤
      I.startConst * ((n:ℝ)⁻¹ + (n:ℝ)^(-(3*κ/2))) := by
  have h := I.initial_separation hn (b:=(n:ℝ)^κ) (by positivity)
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg n),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg n)] at h
  rw [Real.rpow_neg (Nat.cast_nonneg n),show 3*κ/2 = κ*(1/2)*(↑(3:ℕ):ℝ) by push_cast; ring]
  exact h

end VP.Picard.Initial
end
end NewtonI
