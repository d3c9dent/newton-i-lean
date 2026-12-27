import CoulombR3.Section2.RoughTreeVolume
import Mathlib.Data.Finset.Powerset

/-! Sum the selected-group good and bad branches under a common mass bound. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CoulombR3.Section2

/-- The good and bad branches with exactly r retained groups cover the
original event. Their count is bounded by twice the powerset size. -/
theorem rough_groups_branch_union {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) (groups : Finset ι) (r : ℕ) (hr : 2 * r ≤ groups.card)
    (bad hit : ι → Set Ω) {E : Set Ω} (hE : ∀ x ∈ E, ∀ g ∈ groups, x ∈ hit g)
    (B G : ℝ≥0∞)
    (hbad : ∀ J ⊆ groups, J.card = r → μ {x | ∀ g ∈ J, x ∈ bad g} ≤ B)
    (hgood : ∀ J ⊆ groups, J.card = r → μ {x | ∀ g ∈ J, x ∉ bad g ∧ x ∈ hit g} ≤ G) :
    μ E ≤ (2 : ℝ≥0∞) ^ groups.card * (B + G) := by
  classical
  let choices := groups.powersetCard r
  let badBranch (J : Finset ι) := {x | ∀ g ∈ J, x ∈ bad g}
  let goodBranch (J : Finset ι) := {x | ∀ g ∈ J, x ∉ bad g ∧ x ∈ hit g}
  have hsub : E ⊆ ⋃ J ∈ choices, (badBranch J ∪ goodBranch J) := by
    intro x hx
    rcases pigeonhole_bad_vs_good_groups groups r hr (fun g => x ∈ bad g) with hb | hg
    · obtain ⟨J, hJ, hcard⟩ := Finset.exists_subset_card_eq hb
      have hgroups := hJ.trans (Finset.filter_subset _ _)
      exact mem_iUnion.mpr ⟨J, mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr ⟨hgroups,hcard⟩,
        Or.inl (fun g hg => (Finset.mem_filter.mp (hJ hg)).2)⟩⟩
    · obtain ⟨J, hJ, hcard⟩ := Finset.exists_subset_card_eq hg
      have hgroups := hJ.trans (Finset.filter_subset _ _)
      exact mem_iUnion.mpr ⟨J, mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr ⟨hgroups,hcard⟩,
        Or.inr (fun g hg => ⟨(Finset.mem_filter.mp (hJ hg)).2, hE x hx g (hgroups hg)⟩)⟩⟩
  have hcard : choices.card ≤ 2 ^ groups.card := by
    rw [← Finset.card_powerset]
    exact Finset.card_le_card (fun J hJ => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hJ).1)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _J ∈ choices, (B + G) := Finset.sum_le_sum fun J hJ => by
      obtain ⟨hJ', hn⟩ := Finset.mem_powersetCard.mp hJ
      exact (measure_union_le _ _).trans (add_le_add (hbad J hJ' hn) (hgood J hJ' hn))
    _ = (choices.card : ℝ≥0∞) * (B + G) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' (by exact_mod_cast hcard) le_rfl

end CoulombR3.Section2
