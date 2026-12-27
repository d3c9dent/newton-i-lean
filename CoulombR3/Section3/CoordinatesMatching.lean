import CoulombR3.Section3.CoordinatesMatch
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open Sync PinMoment Reduction.Blocks
variable {P Q : GroupSystem n} {T : Twin P Q} {V : Set (Fin n)}
    {L : Layout V} {D : Path (duration P Q) (Op (State n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : State n} {v : Seg (duration P Q)}

variable {β : ℝ}


variable {M : Finset (Sym2 V)}
def Exclusive (M : Finset (Sym2 V)) : Prop :=
  ∀ l : V, ∀ e ∈ M, l ∈ e → ∀ f ∈ M, l ∈ f → e = f

lemma tickets (c : 0 ≤ C) (h : Exclusive M) (l : V) :
    (∑ e ∈ M, ticket C e) l ≤ flat C := by
  rw [Finset.sum_apply]
  by_cases w : ∃ e ∈ M, l ∈ e
  · obtain ⟨e,m,g⟩ := w
    rw [Finset.sum_eq_single_of_mem e m]
    · simp [ticket,share,g,flat]
    intro f mf ne
    have no : l ∉ f := fun hf => ne (h l f mf hf e m g)
    simp [ticket,share,no]
  push Not at w
  rw [Finset.sum_eq_zero fun e he => by simp [ticket,share,w e he]]
  have t := gain_nn c
  unfold flat; positivity

theorem matching_bill (a1 : duration P Q ≤ 1) (hr : |r| ≤ 1)
    (dis : Disjoint S M) (sub : M ⊆ U) (fit : L.Fits (duration P Q))
    (reg : (L.matrix T.ha (lastStage T S U r)).det ≠ 0)
    (y : L.Bound T.ha (lastStage T S U r) Y)
    (cb : L.Cost T.ha (lastStage T S U r) (T.feedback V) 0 ρ Y)
    (c : 0 ≤ C) (d : 0 ≤ δ) (b : 0 ≤ ρ) (h : Exclusive M)
    (near : ∀ i j : V, s(i,j) ∈ M → ∃ s, L.Link i j s ∧ Near T p i j s C δ β) :
    L.Cost T.ha (lastStage T S U r) (T.pile M) (flat C) (M.card * (2*tariff C δ ρ β)) Y := by
  have w : ∀ e ∈ M, L.CostAt T.ha (lastStage T S U r) (T.term e) (ticket C e)
      (2*tariff C δ ρ β) Y := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨s,li,nr⟩ := near i j he
      exact match_bill a1 hr (fun h => Finset.disjoint_left.mp dis h he) (sub he)
        li fit reg y cb c d b nr
  simpa only [Finset.sum_const,nsmul_eq_mul,Twin.pile] using
    (Layout.CostAt.sum M T.term (ticket C) (fun _ => 2*tariff C δ ρ β) w).toCost (tickets c h)

end
end CoulombR3.Section3.Coordinates
