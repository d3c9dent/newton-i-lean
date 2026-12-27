import NewtonI.Count.Fan
import CoulombR3.Section3.CountPin

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Count
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting Reduction NewtonI.Physical
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 2500
variable {V I : Type} [Fintype V] [Fintype I] {D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → PhasePoint} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V} {err : ℝ}

variable {U z M τ F₀ : ℝ} {S : Finset ℕ} {I₀ : ℕ → ℝ}

lemma below (hn : 3 ≤ n) (hc : c ≤ 1) {l : ℕ}
    (hl : (l:ℝ) ≤ 1 + 100*c*Real.log n) : l ≤ 101 * blockCount n := by
  have hp : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hg : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have ha : (1:ℝ) ≤ blockCount n := by
    have h : 1 ≤ blockCount n := Nat.cast_pos.mp (blockCount_pos hp)
    exact_mod_cast h
  have ha' : Real.log n ≤ blockCount n := Nat.le_ceil _
  exact_mod_cast (show (l:ℝ) ≤ 101*blockCount n by nlinarith)

/-- The stamp sum of §8.1. The constant is chosen before both N and the
truncation index, including all admissible c. -/
theorem l_treesum (hz : 0 < z) (U : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ c : ℝ, c ≤ 1 →
      ∑ l ∈ Finset.Icc 1 ⌊1 + 100*c*Real.log n⌋₊, z ^ l / l.factorial *
        sizeMass (blockCount n) l U ≤ C := by
  obtain ⟨D,p,h⟩ := lemma_3_11_treesum hz U
  refine ⟨D,p,fun n hn c hc => h _ _ (Nat.cast_pos.mp (blockCount_pos (by exact_mod_cast hn))) ?_⟩
  by_cases b : 0 ≤ 1 + 100*c*Real.log n
  · exact below hn hc (Nat.floor_le b)
  · rw [Nat.floor_of_nonpos (le_of_not_ge b)]
    exact Nat.zero_le _

/-- A ledger can include all marks and all exceptional coordinates.
Its two bounds are used in different ways, at arbitrary exponential tilt
and without imposing stamps. All constants are uniform over such ledgers. -/
structure Bills (n : ℕ) (C F₀ U M b c : ℝ) (I₀ : ℕ → ℝ) (S : Finset ℕ) : Prop where
  count : ∀ i ∈ S, (i:ℝ) ≤ 1 + 100*c*Real.log n
  nn : ∀ i ∈ S, 0 ≤ I₀ i
  fine : Pays n (blockCount n) C U M I₀ S
  coarse : ∀ i ∈ S, I₀ i ≤ F₀^i * (n:ℝ)^b

theorem sum_sizes (M b U : ℝ) (hc : 0 ≤ C) (hf : 0 < F₀) (ht : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 3 ≤ n → ∀ c : ℝ, c ≤ 1 →
      ∀ S I₀, Bills n C F₀ U M b c I₀ S →
        (∑ i ∈ S, I₀ i) ≤ D * (n:ℝ)^(b+τ) ∧
        ∀ κ : ℝ, 0 < κ → ∀ P : ℝ,
        ∑ i ∈ S.filter (fun i : ℕ => κ * Real.log n / 2 ≤ (i : ℝ)), I₀ i ≤
          treeFee (Real.exp ((|M + P|+1) * 2 / κ) * C) U * (n:ℝ)^(-P) := by
  obtain ⟨D,p,h⟩ := summation_rule M b U hc hf ht
  refine ⟨D,p,?_⟩
  intro n hn c e S I₀ s
  have m : 0 < blockCount n := Nat.cast_pos.mp (blockCount_pos (by exact_mod_cast hn))
  have y (i) (a : i ∈ S) := below hn e (s.count i a)
  exact ⟨h n _ S I₀ (by omega) m y s.nn s.fine s.coarse,
    fun _ k P => s.fine.tail (by omega) m hc y s.nn k P⟩

end
end NewtonI.Count
