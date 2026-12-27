import NewtonI.Start.Capped
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartOnly.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


open Reduction
variable {b σ ζ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}

abbrev Item (G : SimpleGraph V) (m : ℕ) := ConnStampedSubgraph G (Fin m)
def zeroTags (H : Item G m) := ∀ e l, H.1.stamp e = some l → l.val = 0

def initialStamps (w : Sym2 V → ℝ) (e : Sym2 V) (l : Fin m) :=
  if l.val = 0 then w e else 0

lemma initial_stamps (w : Sym2 V → ℝ) (H : Item G m) :
    edgeWeightProd (initialStamps w) H.1 =
      if zeroTags H then ∏ e ∈ edges H.1.sub, w e else 0 := by
  split
  next h =>
    apply Finset.prod_congr rfl
    intro e he
    have t := (H.1.stamp_support e).mpr (CoulombR3.Section2.mem_edgeFinset.mp he)
    cases eq : H.1.stamp e with
    | none => exact (t eq).elim
    | some l => simp [initialStamps,h e l eq]
  next h =>
    unfold zeroTags at h
    push Not at h
    obtain ⟨e,l,he,n⟩ := h
    have mem : e ∈ CoulombR3.Section2.edgeFinset H.1 := CoulombR3.Section2.mem_edgeFinset.mpr
      ((H.1.stamp_support e).mp (by simp [he]))
    exact Finset.prod_eq_zero mem (by simp [he,initialStamps,n])

lemma only_eq (H J : Item G m) (a : zeroTags H) (b : zeroTags J) (sub : H.1.sub = J.1.sub) :
    H = J := by
  apply Subtype.ext
  refine StampedSubgraph.ext sub ?_
  funext e
  have same : H.1.stamp e ≠ none ↔ J.1.stamp e ≠ none := by
    rw [H.1.stamp_support,J.1.stamp_support,sub]
  cases u : H.1.stamp e <;> cases v : J.1.stamp e
  · rfl
  · simp [u,v] at same
  · simp [u,v] at same
  · exact congrArg some (Fin.ext ((a _ _ u).trans (b _ _ v).symm))

def initialP (M c B L : ℝ) (w : Sym2 V → ℝ) (H : Item G m) :=
  weightP M c B L w (initialStamps w) H

lemma ip_nn (M c B L : ℝ) (w : Sym2 V → ℝ) (hn : ∀ e, 0 ≤ w e) (H : Item G m) :
    0 ≤ initialP M c B L w H :=
  weightP_nonneg _ _ _ _ _ _ (by intros; unfold initialStamps; split; exact hn _; positivity) _

theorem initialP_le {M c : ℝ} (hl : 0 ≤ L) (w : Sym2 V → ℝ) (nn : ∀ e, 0 ≤ w e)
    (H : Item G m) :
    initialP M c B L w H ≤
      if zeroTags H then capFactor M w H.1.sub * ∏ e ∈ edges H.1.sub, w e else 0 := by
  rw [initialP,weightP,initial_stamps]
  split
  · rw [mul_assoc]
    have e : 0 ≤ penaltyS c B L H.1 := by unfold penaltyS; positivity
    exact mul_le_of_le_one_left (mul_nonneg (capFactor_pos ..).le
      (Finset.prod_nonneg fun _ _ => nn _)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr e))
  · simp

end
end NewtonI.Start
