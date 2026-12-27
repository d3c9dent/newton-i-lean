import CoulombR3.Section3.CountRule
import CoulombR3.Section3.VolumeFree
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


open TreeVolume
variable {N c R a T A : ℝ}

def stampCost (hn : 3 ≤ N) (c R a T A : ℝ) (i : Fin (blockCount N)) :=
  ((volume.withDensity (free N c R a T A)) (stamp T hn i)).toReal

def freeFee (c R T A : ℝ) := max 1 (FreePin.cost c R T / A)

lemma initial_block (hn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R)
    (hs : c/N ≤ R) (ha : 0 < a) (ht : 0 < T) (hA : 0 < A)
    (i : Fin (blockCount N)) : stampCost hn c R a T A i ≤ freeFee c R T A / blockCount N := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (stamp_bound hn hc hr hs ha ht hA i)
  refine h.trans ?_
  rw [ENNReal.toReal_ofReal',max_le_iff]
  have hx : 0 < freeFee c R T A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  constructor
  · rw [mul_comm (blockCount N:ℝ),← div_div]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · positivity

theorem regular_pin_fees {B : ℝ} {p : ℕ} (hn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R)
    (hs : c/N ≤ R) (ha : 0 < a) (ht : 0 < T) (hA : 0 < A)
    (hb : 1 ≤ B) (s : Finset I) (sp : s.card ≤ p)
    (cost : I → ℝ) (bn : ∀ i, 0 ≤ cost i)
    (normal : ∀ i ∉ s, ∃ j, cost i ≤ stampCost hn c R a T A j)
    (full : ∀ i ∈ s, cost i ≤ B) :
    ∏ i, cost i ≤ (freeFee c R T A / blockCount N) ^ Fintype.card I *
      (blockCount N * B) ^ p := by
  refine exceptional (C:=freeFee c R T A) (Nat.cast_pos.mp (blockCount_pos hn)) (le_max_left _ _) hb s sp cost bn ?_ full
  intro i hi
  obtain ⟨j,h⟩ := normal i hi
  exact h.trans (initial_block hn hc hr hs ha ht hA j)

end
end CoulombR3.Section3.Counting
