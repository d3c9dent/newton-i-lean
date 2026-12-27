import NewtonI.Words.Fold
import CoulombR3.Section3.ExternalCharge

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

abbrev Edges (V : Type) (n : ℕ) := Fin n → Sym2 V
abbrev Bill (V : Type) := ∀ n, Edges V n → ℝ≥0∞

def expand (P : Bill V) : Bill V := fun _ E => 2 * ∑ e, P _ (Fin.cons e E)
def row (P : Bill V) : ℕ → Bill V
  | 0 => P
  | d+1 => expand (row P d)
def credit (P : Bill V) (E : Edges V n) := ∑' d, row P d n E

lemma now (P : Bill V) (E : Edges V n) : P n E ≤ credit P E :=
  le_tsum (f:=fun d => row P d n E) 0

lemma more (P : Bill V) (E : Edges V n) :
    2 * ∑ e : Sym2 V, credit P (Fin.cons e E : Edges V (n+1)) ≤ credit P E := by
  refine le_trans (le_of_eq ?_) (tsum_comp_le_tsum_of_injective Nat.succ_injective
    (fun d => row P d n E))
  simp only [row,expand,credit]
  rw [ENNReal.tsum_mul_left,← tsum_fintype (L:=.unconditional _) (fun e : Sym2 V => ∑' d, row P d (n+1) (Fin.cons e E)),tsum_comm]
  simp only [tsum_fintype]

lemma row_expand (P : Bill V) (d : ℕ) : row P (d+1) = row (expand P) d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg expand ih

lemma row_all (P : Bill V) (d : ℕ) :
    row P d 0 Fin.elim0 = 2^d * ∑ E : Edges V d, P d E := by
  induction d generalizing P with
  | zero =>
    rw [row,pow_zero,one_mul,Fintype.sum_unique]
    exact congrArg _ (Subsingleton.elim _ _)
  | succ d ih =>
    rw [row_expand,ih]
    have he : (∑ E : Edges V (d+1), P _ E) = ∑ u : Edges V d, ∑ e : Sym2 V,
        P _ (Fin.cons e u) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (n:=d) (fun _ => Sym2 V)) (P (d+1)),
        Fintype.sum_prod_type,Finset.sum_comm]
      rfl
    rw [he,pow_succ,mul_assoc,Finset.mul_sum (a:=(2:ℝ≥0∞))]
    rfl

theorem total (P : Bill V) :
    credit P (Fin.elim0 : Edges V 0) = ∑' d, 2^d * ∑ E : Edges V d, P d E := by
  simp only [credit,row_all]

end
end NewtonI.Outside
