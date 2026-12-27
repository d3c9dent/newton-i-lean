import NewtonI.Physical.Neighbors

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

namespace Mask
variable {n K : ℕ} (w : Edge n → ℝ) {F : ℝ} {i j k : Fin n}

def weight (i j : Fin n) := if h : i ≠ j then w (Edge.make h) else 0
def ξ (F : ℝ) (i j : Fin n) := ramp (F/2) F (weight w i j)
def kept (F : ℝ) (i : Fin n) := (Finset.univ.erase i).filter (fun j => F/2 ≤ weight w i j)
def rest (F : ℝ) (i j : Fin n) := (kept w F i).erase j

lemma value (h : i ≠ j) : weight w i j = w (Edge.make h) := by rw [weight,dite_eq_left h]
lemma symmetric (i j : Fin n) : weight w i j = weight w j i := by
  by_cases h : i = j
  · subst j; rfl
  · rw [value w h,value w (Ne.symm h),Edge.flip h]
lemma nn (F : ℝ) (i j : Fin n) : 0 ≤ ξ w F i j := ramp_nn _ _ _
lemma one (F : ℝ) (i j : Fin n) : ξ w F i j ≤ 1 := ramp_one _ _ _
lemma low (hf : 0 < F) (h : weight w i j ≤ F/2) : ξ w F i j = 0 :=
  ramp_low (by linarith : F/2 < F) h
lemma high (hf : 0 < F) (h : F ≤ weight w i j) : ξ w F i j = 1 :=
  ramp_high (by linarith : F/2 < F) h

lemma mem_kept : k ∈ kept w F i ↔ i ≠ k ∧ F/2 ≤ weight w i k := by
  simp [kept,ne_comm]
lemma mem_rest : k ∈ rest w F i j ↔ k ≠ j ∧ i ≠ k ∧ F/2 ≤ weight w i k := by
  rw [rest,Finset.mem_erase,mem_kept]
lemma rest_sub (F : ℝ) (i j : Fin n) : rest w F i j ⊆ others i j := by
  intro k hk
  obtain ⟨h,h',_⟩ := (mem_rest w).mp hk
  exact Finset.mem_erase.mpr ⟨h,Finset.mem_erase.mpr ⟨h'.symm,Finset.mem_univ _⟩⟩

lemma missing (hf : 0 < F) (hk : k ∈ others i j) (h : k ∉ rest w F i j) : ξ w F i k = 0 := by
  obtain ⟨hj,hi⟩ := Finset.mem_erase.mp hk
  have hn := (Finset.mem_erase.mp hi).1
  exact low w hf (le_of_not_ge fun hh => h ((mem_rest w).mpr ⟨hj,hn.symm,hh⟩))

/-- Only stars are needed from the K-edge tree inequality here. -/
def Star (K : ℕ) := ∀ i : Fin n, ∀ S : Finset (Fin n), i ∉ S →
  S.card = K → (∏ j ∈ S, weight w i j) ≤ (n:ℝ)^2

lemma degree (hs : Star w K) (hf : 0 < F) (hK : (n:ℝ)^2 < (F/2)^K) (i : Fin n) :
    (kept w F i).card < K := by
  by_contra! h
  obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq h
  have hn : i ∉ S := fun hi => ((mem_kept w).mp (hS hi)).1 rfl
  have hp : (∏ _ ∈ S, F/2) ≤ ∏ j ∈ S, weight w i j :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun j hj => ((mem_kept w).mp (hS hj)).2)
  rw [Finset.prod_const,hc] at hp
  exact hK.not_ge (hp.trans (hs i S hn hc))

lemma rest_card (hs : Star w K) (hf : 0 < F) (hK : (n:ℝ)^2 < (F/2)^K) (i j : Fin n) :
    ((rest w F i j).card:ℝ) ≤ K := by
  exact_mod_cast (Finset.card_le_card (Finset.erase_subset j (kept w F i))).trans
    (degree w hs hf hK i).le

end Mask

end
end NewtonI.Physical
