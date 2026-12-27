import NewtonI.Outside.Tree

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

namespace Network
variable (A : Network V)

omit [Fintype V] in
lemma gap_le (hs : s ≤ 1) (ht : t ∈ Icc 0 s) (k : Kernel V) (X : Signal V)
    (e : Sym2 V) (j : V) :
    oneStep k X e j t ≤ ∫⁻ u in Icc 0 s, k e u * X j u := by
  apply le_trans _ (lintegral_mono_set (Icc_subset_Icc_right ht.2))
  apply setLIntegral_mono' measurableSet_Icc
  intro u hu
  exact (mul_le_mul_left (ENNReal.ofReal_le_one.mpr (show t-u ≤ 1 by linarith [ht.2,hu.1]))
    (k e u * X j u)).trans_eq (one_mul _)

variable {A} {P : Bill V} {H : Heads V} {y : ℝ≥0∞}

def Start (A : Network V) (H : Heads V) :=
  ∀ i, i ∉ A.measured → ∀ e, ∀ j ∈ A.next i e, H 0 (single e) j (A.pay i)
def From (A : Network V) (H : Heads V) :=
  ∀ e, ∀ j ∈ A.returning e, H 0 (single e) j 1

lemma positions (T : A.Tree k s y P H) (mk : ∀ e, Measurable (k e))
    (hs : s ≤ 1) (hy : 1 ≤ y) (a : A.Start H) (b : credit P (Fin.elim0 : Edges V 0) ≤ y)
    (d : ℕ) : For (A.iter k d) s y := by
  induction d with
  | zero => exact fun _ _ _ => bot_le
  | succ d ih =>
    intro i t ht
    by_cases hi : i ∈ A.measured
    · simpa [iter,hi] using hy
    apply le_trans _ ((more P (Fin.elim0 : Edges V 0)).trans b)
    simp only [iter,ite_eq_right hi,advance]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [Finset.mul_sum]
    exact two (Finset.filter_subset _ e.toFinset) (fun j hj =>
      (mul_le_mul_right (gap_le hs ht k _ e j) _).trans (initial_audit T mk ih (a i hi e j hj)))

lemma returns (T : A.Tree k s y P H) (mk : ∀ e, Measurable (k e))
    (bd : ∀ d, For (A.iter k d) s y) (a : A.From H) :
    A.reflux k (A.sol k) s ≤ credit P (Fin.elim0 : Edges V 0) := by
  rw [A.reflux_sol mk]
  apply iSup_le
  intro d
  refine le_trans ?_ (more P (Fin.elim0 : Edges V 0))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  apply two (Finset.filter_subset _ e.toFinset)
  intro j hj
  have he := initial_audit T mk (bd d) (a e j hj)
  rw [one_mul] at he
  exact he

theorem bounds (mk : ∀ e, Measurable (k e)) (hs : s ≤ 1) (hy : 1 ≤ y)
    (T : A.Tree k s y P H) (a : A.Start H) (b : credit P (Fin.elim0 : Edges V 0) ≤ y)
    {Q : Bill V} {J : Heads V} (U : A.Tree k s y Q J) (f : A.From J) :
    For (A.sol k) s y ∧ A.reflux k (A.sol k) s ≤ credit Q (Fin.elim0 : Edges V 0) := by
  have h := positions T mk hs hy a b
  exact ⟨fun i t ht => iSup_le fun d => h d i t ht,returns U mk h f⟩

end Network

end
end NewtonI.Outside
