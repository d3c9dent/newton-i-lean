import NewtonI.Physical.Mask
import NewtonI.Physical.Forces

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

namespace Prefix
variable {A : Cover.Family} (P : Prefix A) {t : ℝ} {i j k : Fin A.n}

open Mask

def charge (N b U : ℝ) := b^100*Real.sqrt (Real.log N*U/N)
def loss (N b M : ℝ) (K : ℕ) (U : ℝ) := M+((K:ℝ)+1)*charge N b U

structure MaskStop (w : Edge A.n → ℝ) (F M : ℝ) (K : ℕ) : Prop where
  threshold : 0 < F
  large : (A.n:ℝ)^2 < (F/2)^K
  stars : Star w K
  smooth : ∀ i, ∀ t ∈ P.J, ‖P.smooth i (ξ w F i) t‖ ≤ M
  impulse : ∀ e : Edge A.n, P.I e.l e.r ≤ A.b^100*
    Real.sqrt (P.a.A₀*Real.log A.n*w e/A.n)

variable {w : Edge A.n → ℝ} {F M U : ℝ} {K : ℕ}

lemma in_order (h : i ≠ j) :
    P.I (Edge.make h).l (Edge.make h).r = P.I i j := by
  rcases Edge.orientation h with ha|ha
  · rw [ha.1,ha.2]
  · rw [ha.1,ha.2,P.I_symm]

lemma charge_nn (A : Cover.Family) (U : ℝ) : 0 ≤ charge A.n A.b U :=
  mul_nonneg (pow_pos A.bp _).le (Real.sqrt_nonneg _)

lemma one_push (s : P.MaskStop w F M K) (h : i ≠ j) (ht : t ∈ P.J)
    (hu : 0 ≤ U) (hw : weight w i j ≤ U) :
    ‖P.push i j t‖ ≤ charge A.n A.b U := by
  apply (P.push_bound h ht).trans
  rw [← P.in_order h]
  rw [value w h] at hw
  apply (s.impulse (Edge.make h)).trans
  have hl := log_pos_of_three_le P.sample
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hw (mul_pos P.a.cost hl).le).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hl.le P.a.one) hu))
    P.nn.le)) (pow_pos A.bp _).le

lemma lost (s : P.MaskStop w F M K) (h : i ≠ j) (ht : t ∈ P.J) (hu : F ≤ U) :
    ‖(1-ξ w F i j) • P.push i j t‖ ≤ charge A.n A.b U := by
  by_cases he : F ≤ weight w i j
  · rw [high w s.threshold he,sub_self,zero_smul,norm_zero]
    exact charge_nn A U
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (one w F i j))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (Mask.nn w F i j))).trans
    (P.one_push s h ht (s.threshold.le.trans hu) ((le_of_not_ge he).trans hu))

lemma kept_bound (s : P.MaskStop w F M K) (h : i ≠ j) (ht : t ∈ P.J) (hu : F ≤ U)
    (hw : ∀ f, (Edge.make h).Adj f → w f ≤ U) :
    ‖∑ k ∈ others i j, ξ w F i k • P.push i k t‖ ≤ (K:ℝ)*charge A.n A.b U := by
  have he : ∑ k ∈ rest w F i j, ξ w F i k • P.push i k t =
      ∑ k ∈ others i j, ξ w F i k • P.push i k t :=
    Finset.sum_subset (rest_sub w _ _ _) (fun k hk hn => by rw [missing w s.threshold hk hn,zero_smul])
  rw [← he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ rest w F i j, charge A.n A.b U := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hjk,hik,_⟩ := (mem_rest w).mp hk
      have ha := hw _ (Edge.adjacent h hik hjk.symm)
      rw [norm_smul,Real.norm_of_nonneg (Mask.nn w F i k)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (one w F i k)).trans
        (P.one_push s hik ht (s.threshold.le.trans hu) ((value w hik).le.trans ha))
    _ = ((rest w F i j).card:ℝ)*charge A.n A.b U := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (rest_card w s.stars s.threshold s.large i j) (charge_nn A U)

/-- (otherprimitive) for a single member. U includes the threshold
cost as well as a simultaneous bound on the adjacent weights. -/
theorem other_primitive (s : P.MaskStop w F M K) (h : i ≠ j) (ht : t ∈ P.J)
    (hu : F ≤ U) (hw : ∀ f, (Edge.make h).Adj f → w f ≤ U) :
    ‖P.prim i j t‖ ≤ loss A.n A.b M K U := by
  rw [P.restore h (ξ w F i) ht]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (s.smooth i t ht) (P.lost s h ht hu))) (P.kept_bound s h ht hu hw)).trans_eq
  unfold loss
  ring

theorem controlled (s : P.MaskStop w F M K) (e : Edge A.n)
    (hu : F ≤ U) (hw : ∀ f, e.Adj f → w f ≤ U) :
    P.Controlled e.l e.r (loss A.n A.b M K U) := by
  intro t ht
  exact ⟨P.other_primitive s e.ne ht hu (by rwa [Edge.mk_eq]),
    P.other_primitive s e.ne.symm ht hu (by rwa [Edge.flip e.ne,Edge.mk_eq])⟩

end Prefix

end
end NewtonI.Physical
