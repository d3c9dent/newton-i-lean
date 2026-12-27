import NewtonI.Outside.Leaf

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

variable {y : ℝ≥0∞}

theorem end_cost (h : A.Valid) (hy : 1 ≤ y) (ret : Bool) (R : ℕ) (k : Kernel V) (s : ℝ) :
    A.EndCost ret R k s y (A.quote ret R k s y) := by
  intro l n E W z p f he
  apply le_trans _ (Finset.single_le_sum (f:=fun H => A.feeFor ret R k s y H _ E)
    (fun _ _ => bot_le) (A.take p f))
  unfold feeFor
  by_cases h₁ : A.live ret E W
  · have hi := he.resolve_left (not_not.mpr h₁)
    have hl : ¬A.limited ret W.support := by
      rw [limited,nreal,p.trace.covers]
      exact fun hh => hh.elim (not_le_of_gt h₁.1) h₁.2.2
    rw [ite_eq_left hi,one_mul,ite_eq_right hl]
    exact (A.charge h p f k s (A.last_gain h p hi)).trans le_add_self
  apply le_trans _ le_self_add
  rw [mul_left_comm z]
  have hu : (if W.verts 0 ∈ A.r.H.verts then 1 else y) ≤ y := by split; exact hy; exact le_rfl
  exact mul_le_mul' hu (A.charge h p f k s (A.penalty_le p h₁))

theorem control (h : A.Valid) (q : A.Limits R) (hy : 1 ≤ y) (hs : s ≤ 1)
    (mk : ∀ e, Measurable (k e))
    (hp : credit (A.quote false R k s y) (Fin.elim0 : Edges V 0) ≤ y) :
    Network.For (A.net.sol k) s y ∧ A.net.reflux k (A.net.sol k) s ≤
      credit (A.quote true R k s y) (Fin.elim0 : Edges V 0) :=
  Network.bounds mk hs hy (A.tree h q (A.end_cost h hy false R k s)) (A.begin_pos h q) hp
    (A.tree h q (A.end_cost h hy true R k s)) (A.begin_ret h q)

end Scheme

end
end NewtonI.Outside
