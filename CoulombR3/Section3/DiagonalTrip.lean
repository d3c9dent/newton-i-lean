import CoulombR3.Section3.DiagonalAppend
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter
open scoped Interval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b t : ℝ} {f g F G : ℝ → E}


structure Trip (s : ℝ) where
  src : ℝ
  dst : ℝ
  left : src ∈ Icc 0 s
  right : dst ∈ Icc 0 s

variable {s : ℝ}

namespace Trip

def duration (I : Trip s) := |I.dst-I.src|
def sign (I : Trip s) : ℝ := if I.src ≤ I.dst then 1 else -1
def atTime (I : Trip s) (t : ℝ) := I.src + I.sign * t

lemma nn (I : Trip s) : 0 ≤ I.duration := abs_nonneg _
lemma unit (I : Trip s) : |I.sign| = 1 := by unfold sign; split <;> norm_num
lemma start (I : Trip s) : I.atTime 0 = I.src := by simp [atTime]
lemma finish (I : Trip s) : I.atTime I.duration = I.dst := by
  unfold duration atTime sign
  split
  · rw [abs_of_nonneg (by linarith)]; ring
  rw [abs_of_nonpos (by linarith)]; ring

lemma mem (I : Trip s) (t : ℝ) (ht : t ∈ Icc 0 I.duration) : I.atTime t ∈ Icc 0 s := by
  obtain ⟨l,r⟩ := ht
  unfold duration at r
  unfold atTime sign
  split
  · rw [abs_of_nonneg (by linarith)] at r
    constructor <;> linarith [I.left.1,I.right.2]
  rw [abs_of_nonpos (by linarith)] at r
  constructor <;> linarith [I.right.1,I.left.2]

def slot (I : Trip s) : Slot s where
  times := Icc 0 I.duration
  measurable := measurableSet_Icc
  rev := decide (¬ I.src ≤ I.dst)
  offset := I.src
  valid := by
    intro t ht
    have q := I.mem t ht
    by_cases h : I.src ≤ I.dst
    · simpa [atTime,sign,h,add_comm] using q
    simpa [atTime,sign,h,sub_eq_add_neg] using q

lemma pull (I : Trip s) (k : ℝ → ℝ≥0∞) (t : ℝ) (ht : t ∈ Icc 0 I.duration) :
    I.slot.pull k t = k (I.atTime t) := by
  unfold Slot.pull
  rw [indicator_of_mem (show t ∈ I.slot.times from ht),Function.comp_apply]
  congr 1
  by_cases h : I.src ≤ I.dst <;> simp [slot,Slot.clock,atTime,sign,h,sub_eq_add_neg,add_comm]

end Trip

end
end CoulombR3.Section3.Diagonal
