import CoulombR3.Section3.PlainCap
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}


theorem cancel {ι : Type} [DecidableEq ι]
    (E_H E_D E_A : Finset ι) (w : ι → ℝ) {bH bA N ζ : ℝ}
    (hN : 0 < N)
    (hA_sub : E_A ⊆ E_H)
    (hw_pos : ∀ e ∈ E_A, 0 < w e)
    (hcapH : bH * (∏ e ∈ E_H \ E_D, w e) = ∏ e ∈ E_H \ E_D, min (w e) (N ^ ζ))
    (hcapA : bA * (∏ e ∈ E_A \ (E_D ∩ E_A), w e) =
      ∏ e ∈ E_A \ (E_D ∩ E_A), min (w e) (N ^ ζ)) :
    (bH * (∏ e ∈ E_H \ E_D, w e)) / (bA * (∏ e ∈ E_A, w e)) =
      (∏ e ∈ E_H \ (E_D ∪ E_A), min (w e) (N ^ ζ)) * (∏ e ∈ E_D ∩ E_A, (w e)⁻¹) := by
  -- Split `E_A = (E_A \ (E_D ∩ E_A)) ∪ (E_D ∩ E_A)`
  have hA_split : E_A = (E_A \ (E_D ∩ E_A)) ∪ (E_D ∩ E_A) := by
    ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hA_disj : Disjoint (E_A \ (E_D ∩ E_A)) (E_D ∩ E_A) := Finset.sdiff_disjoint
  -- Split `E_H \ E_D = (E_H \ (E_D ∪ E_A)) ∪ (E_A \ (E_D ∩ E_A))`
  have hH_split : E_H \ E_D = (E_H \ (E_D ∪ E_A)) ∪ (E_A \ (E_D ∩ E_A)) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro ⟨heH, heD⟩
      by_cases heA : e ∈ E_A
      · right; exact ⟨heA, fun h => heD h.1⟩
      · left; exact ⟨heH, fun h => h.elim heD heA⟩
    · rintro (⟨heH, hnot⟩ | ⟨heA, hnot⟩)
      · exact ⟨heH, fun heD => hnot (Or.inl heD)⟩
      · exact ⟨hA_sub heA, fun heD => hnot ⟨heD, heA⟩⟩
  have hH_disj : Disjoint (E_H \ (E_D ∪ E_A)) (E_A \ (E_D ∩ E_A)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at he1 he2
    exact he1.2 (Or.inr he2.1)
  have hdenom_eq : bA * (∏ e ∈ E_A, w e) =
      (∏ e ∈ E_A \ (E_D ∩ E_A), min (w e) (N ^ ζ)) * (∏ e ∈ E_D ∩ E_A, w e) := by
    conv_lhs => rw [hA_split, Finset.prod_union hA_disj, ← mul_assoc, hcapA]
  have hnum_eq : bH * (∏ e ∈ E_H \ E_D, w e) =
      (∏ e ∈ E_H \ (E_D ∪ E_A), min (w e) (N ^ ζ)) *
      (∏ e ∈ E_A \ (E_D ∩ E_A), min (w e) (N ^ ζ)) := by
    rw [hcapH, hH_split, Finset.prod_union hH_disj]
  have hcap_pos : 0 < ∏ e ∈ E_A \ (E_D ∩ E_A), min (w e) (N ^ ζ) :=
    Finset.prod_pos fun e he => lt_min (hw_pos e (Finset.mem_sdiff.mp he).1) (Real.rpow_pos_of_pos hN ζ)
  have hDA_pos : 0 < ∏ e ∈ E_D ∩ E_A, w e :=
    Finset.prod_pos fun e he => hw_pos e (Finset.mem_inter.mp he).2
  rw [hnum_eq, hdenom_eq, Finset.prod_inv_distrib]
  field_simp [ne_of_gt hcap_pos, ne_of_gt hDA_pos]

end
end CoulombR3.Section3.FirstEquality
