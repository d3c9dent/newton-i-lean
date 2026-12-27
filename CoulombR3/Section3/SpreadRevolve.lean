import CoulombR3.Section3.SpreadRim
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

variable {Z : Type} [Fintype Z] {F : Z → Z} {a : ℕ → Z} {d i j : ℕ}

lemma retreat (step : ∀ i < d, F (a (i+1)) = a i)
    (g : j ≤ i) (b : i ≤ d) : F^[i-j] (a i) = a j := by
  induction i,g using Nat.le_induction with
  | base => simp
  | succ i m ih =>
    rw [Nat.succ_sub m, iterate_succ_apply,step i b,ih (by omega)]

lemma turn_back (step : ∀ i < d, F (a (i+1)) = a i)
    (endpt : F (a 0) = a d) (u : i ≤ d) (v : j ≤ d) :
    ∃ k < d+1, F^[k] (a i) = a j := by
  rcases le_or_gt j i with l|l
  · exact ⟨_,by omega,retreat step l u⟩
  refine ⟨(d-j)+(1+(i-0)),by omega,?_⟩
  rw [iterate_add_apply,iterate_add_apply,retreat step (Nat.zero_le _) u,
    iterate_one,endpt,retreat step v le_rfl]

def revolve (F : Z → Z) (a : ℕ → Z)
    (s : ∀ i < d, F (a (i+1)) = a i) (r : F (a 0) = a d)
    (cover : ∀ z, ∃ i ≤ d, a i = z) (cnt : Fintype.card Z = d+1) (l : 2 ≤ d) :
    Lag.Circuit Z where
  pred := Equiv.ofBijective F (Finite.surjective_iff_bijective.mp (by
    intro x
    obtain ⟨i,h,rfl⟩ := cover x
    rcases h.eq_or_lt with w|w
    · subst i; exact ⟨_,r⟩
    exact ⟨_,s i w⟩))
  size := by omega
  reach := by
    intro x y
    obtain ⟨i,h,rfl⟩ := cover x
    obtain ⟨j,k,rfl⟩ := cover y
    rw [cnt]
    exact turn_back s r h k

end
end CoulombR3.Section3.Spread
