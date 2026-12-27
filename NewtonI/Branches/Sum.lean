import NewtonI.Branches.Draw
import NewtonI.Branches.Recover

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open SimpleGraph Branches CoulombR3.Section2.Reduction
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

variable {σ : Finset (Arm A.n)} {c : ℝ}

lemma branch_weight (h : IsArmFamily i σ) :
    (∏ l ∈ (Set.toFinite (draw h).edgeSet).toFinset, R.eventW l) =
      ∏ a ∈ σ, Arm.weight R.w i a := by
  rw [draw_finite,allLinks,Finset.prod_biUnion (separated h)]
  refine Finset.prod_congr rfl ?_
  rintro (j|⟨j,k⟩) ha
  · rw [links,Finset.prod_singleton,Arm.weight,R.event_pair (single.mp (h.1 _ ha))]
  obtain ⟨hj,hk,hn⟩ := double.mp (h.1 _ ha)
  rw [links,Finset.prod_pair (diff hk),Arm.weight,R.event_pair hj,R.event_pair hn]

theorem arms_of_short (h : R.shortArms c) : R.arms (5+4/c^2) := by
  intro i
  let S := Finset.univ.filter (fun σ : Finset (Arm A.n) =>
    σ.card ≤ ⌊R.logN⌋₊ ∧ IsArmFamily i σ)
  have good (x : S) := (Finset.mem_filter.mp x.property).2
  let D : S → (Complete A.n).Subgraph := fun x => draw (good x).2
  have inj : Injective D := by
    intro x y eq
    apply Subtype.ext
    apply inject (good x).2 (good y).2
    apply Finset.coe_injective
    rw [← draw_edges (good x).2,← draw_edges (good y).2]
    exact congrArg SimpleGraph.Subgraph.edgeSet eq
  have hh : ∀ J ∈ S.attach.image D, J.Connected ∧ J.coe.IsAcyclic ∧
      (∃ z, ∀ v, J.coe.dist z v ≤ 2) ∧ (J.edgeSet.ncard:ℝ) ≤ 2*Real.log R.N := by
    intro J hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hs,ha⟩ := good x
    refine ⟨Subgraph.connected_iff'.mpr (draw_tree ha).connected,
      (draw_tree ha).isAcyclic,⟨_,draw_short ha⟩,?_⟩
    have h₁ : ((allLinks i x.val).card:ℝ) ≤ 2*(⌊R.logN⌋₊:ℝ) := by
      exact_mod_cast (length_bound ha).trans (Nat.mul_le_mul_left 2 hs)
    change ((draw ha).edgeSet.ncard:ℝ) ≤ _
    rw [draw_count]
    exact h₁.trans (mul_le_mul_of_nonneg_left (Nat.floor_le R.log_pos.le) (by norm_num))
  refine le_trans (le_of_eq ?_) (h _ hh)
  rw [Finset.sum_image inj.injOn]
  change (∑ σ ∈ S, ∏ a ∈ σ, Arm.weight R.w i a) = _
  rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl (fun x _ => (R.branch_weight (good x).2).symm)

end
end NewtonI.Physical.Trial
