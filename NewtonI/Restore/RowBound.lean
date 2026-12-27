import NewtonI.Restore.Ledger

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}


variable {G C D : ℝ}

def firstFee (K : ℕ) (D : ℝ) := (2+2*(K:ℝ))*D
def Small (P Q : Trial A) (i j : Fin A.n) (D : ℝ) :=
  ∀ t ∈ P.commonSet Q, ‖impact P Q i j t‖ ≤ D
lemma smallFlip (p : Small P Q i j D) : Small P Q j i D :=
  fun t ht => by rw [flip,norm_neg]; exact p t ht

structure Inputs (P Q : Trial A) (d D : ℝ) : Prop where
  p : P.Stopped
  q : Q.Stopped
  same : P.q = Q.q
  bulk : ∃ G C, P.BulkBounds G C ∧ Q.BulkBounds G C
  budget : allowance A.n P.q.γ P.q.C₁ A.T ≤ D
  threshold : P.F ≤ P.N^d
  light : 2*Prefix.charge P.N A.b (P.N^d) ≤ D

namespace Inputs
variable (h : Inputs P Q d D)
include h

lemma nn : 0 ≤ D := (mul_nonneg (by norm_num) (Prefix.charge_nn A _)).trans h.light
lemma fee : 0 ≤ firstFee P.q.K D := mul_nonneg (by positivity) h.nn
lemma moderate (ne : i ≠ j)
    (l : P.w i j ≤ P.N^d) (m : Q.w i j ≤ Q.N^d) : Small P Q i j D :=
  fun _ ht => (Restore.light h.p h.q ne ht l m).trans h.light
lemma side (ne : i ≠ j) (a : j ∉ row P Q i) : Small P Q i j D := by
  have u := h.threshold
  have b : Q.F ≤ Q.N^d := by rw [Trial.F,← h.same]; exact u
  exact h.moderate ne ((le_of_not_gt fun g => a (Finset.mem_union_left _
    (P.strong_mem.mpr ⟨ne,g⟩))).trans u) ((le_of_not_gt fun g => a (Finset.mem_union_right _
    (Q.strong_mem.mpr ⟨ne,g⟩))).trans b)

lemma row_estimate {T : Finset (Fin A.n)} (m : T ⊆ row P Q i)
    (k : ∀ j ∈ T, Small P Q i j D) (ht : t ∈ P.commonSet Q) :
    ‖∑ j ∈ T, impact P Q i j t‖ ≤ (2*(P.q.K:ℝ))*D := by
  have z : (T.card:ℝ) ≤ 2*(P.q.K:ℝ) := by
    exact_mod_cast ((Finset.card_le_card m).trans (size h.p h.q h.same i).le)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ D (fun j hj => k j hj t ht)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right z h.nn

lemma alone (k : ∀ j ∈ row P Q i, Small P Q i j D) (ht : t ∈ P.commonSet Q) :
    ‖delta P Q i t‖ ≤ D + (2*(P.q.K:ℝ))*D := by
  obtain ⟨_,_,a,b⟩ := h.bulk
  apply (norm_le_norm_sub_add _ _).trans
  exact add_le_add (omit_both a b h.p h.q h.same h.budget i ht)
    (h.row_estimate Finset.Subset.rfl k ht)

lemma one (ne : i ≠ j) (k : ∀ l ∈ row P Q i, l ≠ j → Small P Q i l D) :
    Partial P Q i j (firstFee P.q.K D) := by
  intro t ht
  unfold firstFee
  by_cases v : j ∈ row P Q i
  · obtain ⟨_,_,a,b⟩ := h.bulk
    have r := omit_both a b h.p h.q h.same h.budget i ht
    rw [← Finset.sum_erase_add _ _ v,add_comm,← sub_sub] at r
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add r (h.row_estimate
      (Finset.erase_subset j _) (fun _ hl => k _ (Finset.mem_erase.mp hl).2
        (Finset.mem_erase.mp hl).1) ht)).trans ?_)
    linarith only [h.nn]
  refine (norm_sub_le _ _).trans ?_
  linarith only [h.alone (fun l hl => k l hl (fun a => v (a ▸ hl))) ht,h.side ne v t ht]
end Inputs

end
end NewtonI.Restore
