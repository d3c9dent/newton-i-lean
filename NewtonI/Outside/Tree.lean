import NewtonI.Outside.Extend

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

abbrev Heads (V : Type) := ∀ l, Edges V (l+1) → V → ℝ≥0∞ → Prop
abbrev For (X : Signal V) (s : ℝ) (Y : ℝ≥0∞) := ∀ i t, t ∈ Icc 0 s → X i t ≤ Y

/-- Terminal costs depend on the real list only. The invariant may carry
any lift and its accumulated binary price. -/
structure Tree (k : Kernel V) (s : ℝ) (Y : ℝ≥0∞) (P : Bill V) (H : Heads V) : Prop where
  rule : ∀ l E i v, H l E i v →
    v * ((if i ∈ A.measured then 1 else Y) * edgeWordWeight k s E) ≤ P _ E ∨
    i ∉ A.measured ∧ ∀ e, ∀ j ∈ A.next i e, H (l+1) (Fin.cons e E) j (v*A.pay i)

variable {A} {P : Bill V} {H : Heads V} {y v₀ : ℝ≥0∞}

lemma audit (T : A.Tree k s y P H) (mk : ∀ e, Measurable (k e))
    (bd : For (A.iter k d) s y)
    {E : Edges V (l+1)} (h : H l E i v₀) :
    v₀ * weighted k s E (A.iter k d i) ≤ credit P E := by
  induction d generalizing l i v₀ with
  | zero => simp [iter,weighted]
  | succ d ih =>
    rcases T.rule _ E i v₀ h with a|⟨hi,hj⟩
    · apply le_trans _ (a.trans (now P E))
      apply mul_le_mul_right
      apply weighted_le s E mk
      intro t ht
      split
      next hm => simp [iter,hm]
      exact bd i t ht
    have b : For (A.iter k d) s y := fun j t ht =>
      (A.inc k (Nat.le_succ d) j t).trans (bd j t ht)
    have he : A.iter k (d+1) i = A.advance k (A.iter k d) i := by simp [iter,hi]
    rw [he,A.extend mk (A.it_meas mk d) s E i,← mul_assoc,Finset.mul_sum]
    apply le_trans _ (more P E)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [Finset.mul_sum]
    exact two (Finset.filter_subset _ e.toFinset) (fun j hj' => ih b (hj e j hj'))

def single (e : Sym2 V) : Edges V 1 := Fin.cons e Fin.elim0

lemma initial_audit (T : A.Tree k s y P H) (mk : ∀ e, Measurable (k e))
    (bd : For (A.iter k d) s y)
    (h : H 0 (single e) i v₀) :
    v₀ * (∫⁻ t in Icc (0:ℝ) s, k e t * A.iter k d i t) ≤ credit P (single e) := by
  have he := audit T mk bd h
  rw [initial] at he
  exact he

end Network

end
end NewtonI.Outside
