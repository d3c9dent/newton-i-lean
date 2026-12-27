import NewtonI.Append.Partition

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Append
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {u v x y : V} {e f : Sym2 V} {n m j R : ℕ}
variable {w : Sym2 V → ℝ} {wl : Sym2 V → Fin m → ℝ} {M C : ℝ}
variable {D H J : Support V} {F : Finset (Sym2 V)}
local notation "rk" => CoulombR3.Section3.exteriorRank

variable {K : ℕ} {δ N c B α ε : ℝ} {high : Prop}

def drop (high : Prop) (α ε : ℝ) := 4*ε - if high then α else 0
def factor (high : Prop) (j : ℕ) (Z : ℝ) := if high ∧ j = 0 then Z*Z else Z

lemma compensate (hn : 1 < N) (he : 0 < ε) (ha : α ≤ 1)
    (ht : rankThreshold K δ j ≤ 1+ε)
    (hu : 0 < j → rankThreshold K δ j ≤ 1+ε-α) :
    N^(ε + rankThreshold K δ j) ≤ factor high j (N^(1-ε)) * N^drop high α ε := by
  have hp := zero_lt_one.trans hn
  unfold factor drop
  by_cases hh : high
  · rw [ite_eq_left hh]
    by_cases h : j = 0
    · rw [ite_eq_left (show high ∧ j = 0 from ⟨hh,h⟩),← Real.rpow_add hp,← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
    rw [ite_eq_right (show ¬(high ∧ j = 0) from fun p => h p.2),← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith [hu (Nat.pos_of_ne_zero h)])
  rw [ite_eq_right hh,ite_eq_right (show ¬(high ∧ j = 0) from fun p => hh p.1),
    ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)

/-- All choices of appended pairs are handled in the same layer. -/
theorem divide (L : Prices M (N^(1-ε)) w wl)
    (hc : 0 < c) (hb : 0 < B) (hn : 1 < N) (hp : 0 ≤ C)
    (hB : (C+276)^2/B^2 ≤ ε) (he : 0 < ε) (ha : α ≤ 1)
    (ht : rankThreshold K δ j ≤ 1+ε)
    (hu : 0 < j → rankThreshold K δ j ≤ 1+ε-α)
    (P : rankBudget K R δ N M c B F w wl)
    (S : Finset (Support V)) (t : Support V → Support V)
    (hD : ∀ D ∈ S, D.Connected ∧ D.edgeSet.Nonempty ∧
      Grown H D (t D) F (N^(1-ε)) M C high w wl ∧ (t D).edgeSet.ncard = n ∧ rk F (t D) = j)
    (hs : (n:ℝ) ≤ 2*c*Real.log N) (hj : j ≤ R) :
    ∑ D ∈ S, supportSumF M C w wl D ≤ Real.exp (2*(n:ℝ)/c) * N^drop high α ε := by
  have hi : Set.InjOn t ↑S := by
    intro D hd E heq h
    obtain ⟨dc,de,d,_⟩ := hD D hd
    obtain ⟨ec,ee,e,_⟩ := hD E heq
    apply recover dc de ec ee
    rw [← d.original,← e.original,h]
  have fp : 0 < factor high j (N^(1-ε)) := by
    have := zero_lt_one.trans hn
    unfold factor
    split <;> positivity
  apply le_of_mul_le_mul_left _ fp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ J ∈ S.image t, supportSumF M (C+276) w wl J := by
      rw [Finset.sum_image hi]
      apply Finset.sum_le_sum
      intro D hd
      obtain ⟨_,_,p,_,eq⟩ := hD D hd
      rw [← eq]
      exact p.price
    _ ≤ Real.exp (2*(n:ℝ)/c) * N^(ε + rankThreshold K δ j) := by
      apply fixed hc hb hn (by linarith) L.nn P _ _ hs hj hB
      intro J hJ
      obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp hJ
      exact (hD D hd).2.2.2
    _ ≤ _ := by
      rw [mul_left_comm (factor high j _)]
      exact mul_le_mul_of_nonneg_left (compensate hn he ha ht hu) (Real.exp_pos _).le

end
end NewtonI.Append
