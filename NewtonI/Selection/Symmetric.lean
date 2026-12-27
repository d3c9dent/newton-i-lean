import NewtonI.Branches.Extend
import NewtonI.Selection.Series

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

open Branches
variable (P : Ranks) {α c B ξ : ℝ}

abbrev starPrice (c : ℝ) (k : ℕ) := Real.exp (((k:ℝ)+1)^2/(c^2*Real.log R.N))
def symmetricSum (i j : Fin A.n) (k : ℕ) :=
  ∑ J ∈ (others i j).powersetCard k, ∏ l ∈ J, R.w i l

lemma leaf_cost (ne : i ≠ j) (J : Leaves i j k) :
    R.w i j * (∏ l ∈ J.val, R.w i l) ≤ R.starPrice c k *
      (∑ H : Chart A with H.1.sub = extendBy ne J, R.paperWeight P c B H) := by
  have h := legal (away ne J)
  have t := draw_tree h
  have u := radius_two_sum (c:=c) (B:=B) (N:=R.N)
    (zero_lt_one.trans_le (R.cap_ge P)) _ (fun l => (R.event_pos l).le)
    _ R.part_nn R.part_sum (extendBy ne J) (Subgraph.connected_iff'.mpr t.connected)
    t.isAcyclic (root h) (draw_short h)
  rw [extend_size,Nat.cast_add,Nat.cast_one] at u
  refine le_trans (le_of_eq ?_) u
  rw [extendBy,R.star_product,Finset.prod_insert (split_leaves J).2.1]

theorem star_symmetric (hn : P.ν = R.L.nu) (s : R.Stopped)
    (st : R.starStop P c B α ξ) (hb : R.P.tiny e) (hi : e.touch i) (hj : e.touch j)
    (ne : i ≠ j) (k : ℕ) :
    R.symmetricSum i j k ≤ R.N^ξ * R.starPrice c k := by
  have eq := Edge.ext hi hj ne
  subst e
  have hd := fun x : Leaves i j k => has_edge ne x
  have hr := fun x : Leaves i j k =>
    R.star_rank P hn s hb hi (away ne x) (hd x)
  have t := R.fibres_le P c B α (extendBy ne) (extend_injective ne) hd hr
  have u := (t.trans (st _ hb))
  rw [← Mask.value R.G.w ne] at u
  apply le_of_mul_le_mul_left _ (R.wp ne)
  unfold symmetricSum
  rw [← Finset.sum_coe_sort,Finset.mul_sum]
  calc
    _ ≤ ∑ J : Leaves i j k, R.starPrice c k *
        (∑ H : Chart A with H.1.sub = extendBy ne J, R.paperWeight P c B H) :=
      Finset.sum_le_sum fun J _ => R.leaf_cost P ne J
    _ ≤ R.starPrice c k * (R.N^ξ * R.w i j) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left u (Real.exp_nonneg _)
    _ = _ := by ring

end
end NewtonI.Physical.Trial
