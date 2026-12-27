import NewtonI.Words.Lift

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace

namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {E V : Type*} {G : SimpleGraph V}

namespace Lift
variable [DecidableEq E] {A D : Finset E} {m : ℕ}

theorem extend (h : A ⊆ D) (w : E → Fin m → ℝ) (hw : ∀ e l, 0 ≤ w e l)
    (P : (A → Fin m) → Prop) (Q : (D → Fin m) → Prop)
    (hq : ∀ ℓ, P ℓ → ∀ σ, (∀ e : A, σ (⟨e.val,h e.2⟩ : D) = ℓ e) → Q σ) :
    (∑ ℓ ∈ Finset.univ.filter P, mass w ℓ) * (∏ e ∈ D \ A, ∑ j, w e j) ≤
      ∑ σ ∈ Finset.univ.filter Q, mass w σ := by
  let F : Finset (Split A D m) := Finset.univ.filter P ×ˢ Finset.univ
  have hf : F.image merge ⊆ Finset.univ.filter Q := by
    intro σ hσ
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq _ (Finset.mem_filter.mp
      (Finset.mem_product.mp hp).1).2 _ (in_first h p)⟩
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f:=mass w) hf
    (fun _ _ _ => Finset.prod_nonneg (fun _ _ => hw _ _)))
  rw [Finset.sum_image (inj h).injOn,← Finset.prod_coe_sort (D \ A),Fintype.prod_sum,
    Finset.sum_mul_sum]
  unfold F
  rw [Finset.sum_product]
  exact le_of_eq (Finset.sum_congr rfl (fun ℓ _ => Finset.sum_congr rfl
    (fun σ _ => (mass_split h w (ℓ,σ)).symm)))
end Lift

variable [Fintype V] {m : ℕ} {D H : G.Subgraph}
def legal (h : support D ⊆ support H) (hm : 0 < m) (C : ℝ) (ℓ : support D → Fin m) :=
  ∀ σ : support H → Fin m, (∀ e : support D, σ ⟨e.val,h e.2⟩ = ℓ e) →
    stampVariation (stampedOfEdgeFun hm H σ) ≤ C

theorem extend_support (h : support D ⊆ support H) (hm : 0 < m) (C : ℝ)
    (w : Sym2 V → Fin m → ℝ) (hw : ∀ e l, 0 ≤ w e l) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ e ∈ support H \ support D, 1 ≤ ∑ j, w e j) :
    restricted D b w (legal h hm C) ≤ supportF hm H b w C := by
  apply mul_le_mul_of_nonneg_left _ hb
  have hh := Lift.extend h w hw (legal h hm C)
    (fun σ => stampVariation (stampedOfEdgeFun hm H σ) ≤ C) (fun _ hl => hl)
  exact le_trans (le_mul_of_one_le_right
    (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hw _ _)
    (Finset.one_le_prod₀ hp)) hh

end
end NewtonI.Words
