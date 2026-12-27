import NewtonI.Net.Inverse

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

variable {k : ℕ} (G : TestGroup k)

abbrev near (i j : Fin k) (m : ℕ) :=
  Icc 0 G.t₁ ∩ {t | G.r i j t ≤ radius k G.Z (G.t₁/2^m)}
def meetings (i j : Fin k) (m : ℕ) :=
  Finset.univ.filter (fun z : Fin (2^m) => (near G i j m ∩ dyadInterval G.t₁ m z).Nonempty)

lemma sparse_of_cells (hs : 0 < G.t₁)
    (hd : ∀ i j, G.sim i j → ∀ t ∈ G.J, (G.Z * G.r i j t ^ 3)⁻¹ ≤ G.N^2)
    {J : ℕ} (hc : ∀ i j, G.sim i j → ∀ m, (meetings G i j m).card ≤ J) :
    Sparse G (k*k*J) := by
  constructor
  · intro m j hj
    have hsub := dyadInterval_subset_J G hs hj
    rw [dyadInterval_eq_Icc_dyadic] at hsub
    have he := intervalB_le G.toGroupSystem (M:=(k:ℝ)^2*G.N^2)
      (dyadicLeft_le_right hs.le m j) hsub (fun t ht =>
        pairDensity_le_of_each_le _ (sq_nonneg _) (fun i j h => hd i j h t (hsub ht)))
    have h₁ : 1 ≤ G.N := by linarith [G.hN3]
    have h₂ := le_mul_of_one_le_right (add_nonneg zero_le_one G.hL₀) (one_le_pow₀ h₁ (n:=2))
    exact he.trans (by linarith)
  intro m hm
  let F (ij : Fin k × Fin k) := if G.sim ij.1 ij.2 then meetings G ij.1 ij.2 m else ∅
  have hsub : (Finset.univ.filter (fun z : Fin (2^m) => badDyadicInterval G m z)) ⊆
      Finset.univ.biUnion F := by
    intro z hz
    obtain ⟨i,j,t,hi,ht,hr⟩ := badDyadicInterval_exists_pair G hs z.isLt hm (Finset.mem_filter.mp hz).2
    refine Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,?_⟩
    have he : t ∈ Icc 0 G.t₁ := by
      have ht' : t ∈ Icc G.t₀ G.t₁ := dyadInterval_subset_J G hs z.isLt ht
      rwa [G.ht₀] at ht'
    change z ∈ (if G.sim i j then meetings G i j m else ∅)
    rw [ite_eq_left hi]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,⟨he,hr.le⟩,ht⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ ij, (F ij).card
    _ ≤ ∑ _ : Fin k × Fin k, J := Finset.sum_le_sum (fun ij _ => by
      dsimp [F]
      split
      · exact hc _ _ (by assumption) _
      · simp)
    _ = _ := by simp

end
end NewtonI.Net
