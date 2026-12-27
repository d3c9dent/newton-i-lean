import NewtonI.Selection.Symmetric

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Series
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3500
variable {ι : Type*} {k m : ℕ} {S : Finset ι} {w : ι → ℝ} {N c L ξ z : ℝ}

def elementary (w : ι → ℝ) (S : Finset ι) (k : ℕ) :=
  ∑ J ∈ S.powersetCard k, ∏ j ∈ J, w j

lemma nn (hw : ∀ i, 0 ≤ w i) (S : Finset ι) (k : ℕ) : 0 ≤ elementary w S k :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg (fun i _ => hw i)
lemma zero (w : ι → ℝ) (S : Finset ι) : elementary w S 0 = 1 := by simp [elementary]
lemma one (w : ι → ℝ) (S : Finset ι) : elementary w S 1 = ∑ j ∈ S, w j := by
  simp [elementary,Finset.powersetCard_one]
lemma mul (w : ι → ℝ) (S : Finset ι) (k : ℕ) (z : ℝ) :
    elementary (fun i => z * w i) S k = z^k*elementary w S k := by
  rw [elementary,elementary,Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hJ).2]

lemma split_size (hw : ∀ i, 0 ≤ w i) (S : Finset ι) (k m : ℕ) :
    elementary w S (k+m) ≤ elementary w S k * elementary w S m := by
  let T := S.powersetCard (k+m)
  have get (J : Finset ι) (hj : J ∈ T) : ∃ U ⊆ J, U.card = m := by
    obtain ⟨U,h⟩ := (Finset.powersetCard_nonempty.mpr
      (show m ≤ J.card by rw [(Finset.mem_powersetCard.mp hj).2];omega))
    exact ⟨U,Finset.mem_powersetCard.mp h⟩
  choose! D hd using get
  let f (J : Finset ι) := (J \ D J,D J)
  have recover (J) (hJ : J ∈ T) : (f J).1 ∪ (f J).2 = J :=
    Finset.sdiff_union_of_subset (hd J hJ).1
  have inj : InjOn f (↑T : Set _) := by
    intro x hx y hy eq
    exact (recover x hx).symm.trans (by rw [eq,recover _ hy])
  let g (p : Finset ι × Finset ι) := (∏ i ∈ p.1, w i) * ∏ i ∈ p.2, w i
  have sub : T.image f ⊆ S.powersetCard k ×ˢ S.powersetCard m := by
    intro p hp
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hu,hc⟩ := hd J hJ
    obtain ⟨hs,he⟩ := Finset.mem_powersetCard.mp hJ
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.Subset.trans Finset.sdiff_subset hs,?_⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hu hs,hc⟩⟩
    change (J \ D J).card = k
    rw [Finset.card_sdiff_of_subset hu,hc,he,Nat.add_sub_cancel]
  calc
    _ = ∑ p ∈ T.image f, g p := by
      rw [Finset.sum_image inj]
      exact Finset.sum_congr rfl fun J hJ => (Finset.prod_sdiff (f:=w) (hd J hJ).1).symm
    _ ≤ ∑ p ∈ S.powersetCard k ×ˢ S.powersetCard m, g p :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun p _ _ =>
        mul_nonneg (Finset.prod_nonneg fun i _ => hw i) (Finset.prod_nonneg fun i _ => hw i)
    _ = _ := by rw [Finset.sum_product,elementary,elementary,Finset.sum_mul_sum]

end
end NewtonI.Series
