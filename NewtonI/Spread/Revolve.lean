-- Adapted from CoulombR3/Section3/SpreadRevolve.lean for Newton-I §8.7.
import NewtonI.Spread.Rim
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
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
    CoulombR3.Section3.Lag.Circuit Z where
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
end NewtonI.Spread
