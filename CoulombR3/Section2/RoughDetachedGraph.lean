import CoulombR3.Section2.RoughIntegrationOrder

/-! Cutting all the crossings of a selected band separates its centre
from every opposing endpoint outside that band. -/

namespace CoulombR3.Section2
open SimpleGraph

variable {V : Type*}

/-- Edges that remain after the crossings of at least one chosen
distance level have been removed. -/
def roughShellForest {ι : Type*} (D : SimpleGraph V) (centre : ι → V) (level : ι → ℕ) :
    SimpleGraph V where
  Adj x y := D.Adj x y ∧ ∀ i, (D.dist (centre i) x ≤ level i ↔ D.dist (centre i) y ≤ level i)
  symm := ⟨fun {_ _} h => ⟨h.1.symm, fun i => (h.2 i).symm⟩⟩
  loopless := ⟨fun _ h => D.loopless.irrefl _ h.1⟩

theorem roughShellForest_same_side {ι : Type*} {D : SimpleGraph V}
    {centre : ι → V} {level : ι → ℕ} {x y : V}
    (h : (roughShellForest D centre level).Reachable x y) (i : ι) :
    D.dist (centre i) x ≤ level i ↔ D.dist (centre i) y ≤ level i := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hadj.2 i).trans ih

/-- Selected centres lie in distinct components and their opposing
endpoints lie outside every selected component. -/
theorem roughShellForest_distinct_endpoints {ι : Type*} (D : SimpleGraph V)
    (centre opposite : ι → V) (level : ι → ℕ)
    (hcentres : ∀ i j, i ≠ j → level i < D.dist (centre i) (centre j))
    (hopposite : ∀ i j, level i < D.dist (centre i) (opposite j)) :
    (∀ i j, i ≠ j → ¬ (roughShellForest D centre level).Reachable (centre i) (centre j)) ∧
    (∀ i j, ¬ (roughShellForest D centre level).Reachable (centre i) (opposite j)) := by
  have hcentre (i : ι) : D.dist (centre i) (centre i) ≤ level i := by simp
  constructor
  · exact fun i j hij h => (Nat.not_le_of_lt (hcentres i j hij)) ((roughShellForest_same_side h i).mp (hcentre i))
  · exact fun i j h => (Nat.not_le_of_lt (hopposite i j)) ((roughShellForest_same_side h i).mp (hcentre i))

/-- Each removed edge is a crossing between consecutive distance
levels. This identifies the required shell crossings inside the band. -/
theorem roughShellForest_crossing {ι : Type*} (D : SimpleGraph V) (hD : D.Connected)
    (centre : ι → V) (level : ι → ℕ) {x y : V} (hxy : D.Adj x y)
    (h : ¬ (roughShellForest D centre level).Adj x y) :
    ∃ i, (D.dist (centre i) x = level i ∧ D.dist (centre i) y = level i + 1) ∨
      (D.dist (centre i) y = level i ∧ D.dist (centre i) x = level i + 1) := by
  classical
  have hfail : ¬ ∀ i, D.dist (centre i) x ≤ level i ↔ D.dist (centre i) y ≤ level i :=
    fun hf => h ⟨hxy, hf⟩
  obtain ⟨i, hi⟩ := not_forall.mp hfail
  have h₁ := hD.dist_triangle (u := centre i) (v := x) (w := y)
  have h₂ := hD.dist_triangle (u := centre i) (v := y) (w := x)
  have hlen : D.dist x y ≤ 1 := by simpa using D.dist_le hxy.toWalk
  have hlen' : D.dist y x ≤ 1 := by rwa [dist_comm]
  refine ⟨i, ?_⟩
  by_cases hx : D.dist (centre i) x ≤ level i <;> by_cases hy : D.dist (centre i) y ≤ level i
  · exact (hi ⟨fun _ => hy, fun _ => hx⟩).elim
  · left; omega
  · right; omega
  · exact (hi ⟨fun h => (hx h).elim, fun h => (hy h).elim⟩).elim

end CoulombR3.Section2
