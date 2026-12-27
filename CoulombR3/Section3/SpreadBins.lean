import CoulombR3.Section3.SpreadGap
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume Lag
variable {B : ExtendedBackground} {L : RoughSpatialField}
  {data : RoughFieldData B.Tbar B.T}
  {T R a A d b C r u s D₁ p q t W U Q : ℝ} {z : PhasePoint} {j : RoughPin} {K : ℝ≥0∞}

def count (N : ℝ) := ⌊6 * Real.log N / Real.log 2⌋₊ + 1
abbrev Bin (N : ℝ) := Fin (count N)
def bin (N : ℝ) (i : Bin N) := N^(-3:ℝ) * 2^i.val
def Limited (N x : ℝ) := N^(-3:ℝ) ≤ x ∧ x ≤ N^(3:ℝ)

lemma bin_pos (h : 0 < N) (i : Bin N) : 0 < bin N i := by unfold bin; positivity

lemma locate (h : 1 ≤ N) (b : Limited N x) :
    ∃ i : Bin N, bin N i ≤ x ∧ x ≤ 2*bin N i := by
  have p : 0 < N := by linarith
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have y := (Real.rpow_pos_of_pos p _).trans_le b.1
  have m := Real.log_le_log (Real.rpow_pos_of_pos p _) b.1
  have d := Real.log_le_log y b.2
  rw [Real.log_rpow p] at m d
  let j := (Real.log x - (-3)*Real.log N)/Real.log 2
  have j₀ : 0 ≤ j := div_nonneg (sub_nonneg.mpr m) l.le
  let i : Bin N := ⟨⌊j⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
    (by linarith) l.le))⟩
  have u : i.val * Real.log 2 ≤ Real.log x - (-3)*Real.log N :=
    (le_div_iff₀ l).mp (Nat.floor_le j₀)
  have v : Real.log x - (-3)*Real.log N < (i.val+1:ℝ)*Real.log 2 :=
    (div_lt_iff₀ l).mp (Nat.lt_floor_add_one j)
  have k : Real.log (bin N i) = -3*Real.log N + i.val * Real.log 2 := by
    rw [bin,Real.log_mul (by positivity) (by positivity),Real.log_rpow p,Real.log_pow]
  have q := bin_pos p i
  refine ⟨i,(Real.log_le_log_iff q y).mp (by linarith), (Real.log_le_log_iff y (by positivity)).mp ?_⟩
  rw [Real.log_mul (by norm_num) q.ne']
  linarith

lemma count_le (h : 3 ≤ N) :
    (count N : ℝ) ≤ (6/Real.log 2 + 1)*Real.log N := by
  have b := one_lt_log_of_three_le h
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold count
  push_cast
  have p : 0 ≤ Real.log N := by linarith
  refine (add_le_add (Nat.floor_le (show 0 ≤ 6 * Real.log N / Real.log 2 by positivity)) b.le).trans_eq ?_
  ring

end
end CoulombR3.Section3.Spread
