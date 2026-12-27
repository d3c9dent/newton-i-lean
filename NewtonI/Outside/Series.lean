import NewtonI.Outside.Total

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {i j v : V} {e f : Sym2 V} {n m l d : ℕ}
variable {s t L Y : ℝ} {k : Kernel V} {X Z : Signal V}

open Words
variable {B Reg : Set (Sym2 V)} {W : FullWalk V n} {E : Edges V l}
variable {r : Rules V} {R M : ℕ} {H : (⊤ : SimpleGraph V).Subgraph}

namespace Scheme
variable (A : Scheme V) {ret : Bool} {z : ℝ≥0∞}

def totalBill (ret : Bool) (R : ℕ) (k : Kernel V) (s : ℝ) (y : ℝ≥0∞) :=
  ∑ H ∈ A.takes ret R, A.supportBill ret R k s y H

/-- No infinite-path remainder. Each finite Picard iterate is bounded
using the same budget. Monotone convergence then controls returns. -/
theorem series_bound (h : A.Valid) (q : A.Limits R) {y : ℝ≥0∞}
    (hy : 1 ≤ y) (hs : s ≤ 1) (mk : ∀ e, Measurable (k e))
    (hp : A.totalBill false R k s y ≤ y) :
    Network.For (A.net.sol k) s y ∧ A.net.reflux k (A.net.sol k) s ≤ A.totalBill true R k s y := by
  obtain ⟨u,v⟩ := A.control h q hy hs mk ((A.whole_cost false R k s y).trans hp)
  exact ⟨u,v.trans (A.whole_cost true R k s y)⟩

end Scheme

end
end NewtonI.Outside
