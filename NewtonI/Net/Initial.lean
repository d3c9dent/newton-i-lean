import NewtonI.Net.Finite

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

variable {α : Type*} {M b d N : ℝ} {k : ℕ}

def initExponent (k : ℕ) (M : ℝ) := (8*M+4)^(6*k)+9*k
lemma init_nn (k : ℕ) (hm : 0 ≤ M) : 0 ≤ initExponent k M := by unfold initExponent; positivity

lemma initial_count (hk : 3 ≤ N) (hm : 0 ≤ M) (k : ℕ) :
    (8*M+4)^(6*k)*N^(9*k) ≤ Real.exp (initExponent k M*Real.log N) := by
  have hl := one_le_log_of_three_le hk
  have hp : 0 < N := by linarith
  rw [initExponent,add_mul,Real.exp_add]
  refine mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos _).le
  · apply (le_mul_of_one_le_right (by positivity) hl).trans
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  · rw [show 9*(k:ℝ) = ↑(9*k:ℕ) by push_cast; rfl,Real.exp_natCast_mul,Real.exp_log hp]

/-- Realized initial grid, also used at exactly zero observation time. -/
theorem initial_grid (P : α → Prop) (x v : α → Fin k → R3)
    (hm : 0 ≤ M) (hn : 3 ≤ N) (hd : N⁻¹ ≤ d) (hb : N⁻¹ ≤ b)
    (h : ∀ a, P a → ∀ i, ‖x a i‖ ≤ M ∧ ‖v a i‖ ≤ M) :
    Covered P (Real.exp (initExponent k M*Real.log N)) (fun a a' =>
      (∀ i, ‖x a i-x a' i‖ ≤ d*b) ∧ ∀ i, ‖v a i-v a' i‖ ≤ b) := by
  have hp : 0 < N := by linarith
  have hd' := (inv_pos.mpr hp).trans_le hd
  have hb' := (inv_pos.mpr hp).trans_le hb
  let z : Fin k → R3 := fun _ => 0
  let S := posCover (d*b/4) M (by positivity) hm z
  let T := velCover (b/4) M (by positivity) hm z
  let code := fun a => (posGrid (d*b/4) (x a),velGrid (b/4) (v a))
  refine Covered.realize (S ×ˢ T) ?_ (fun a w => code a = w) ?_ ?_
  · apply le_trans _ (initial_count hn hm k)
    apply le_trans _ (initialBound_le k M d N b .leaf hd' hp (by linarith) hb' hb hm)
    have h0 : leafScale d N (DyadicTree.leafAt .leaf ⟨0,DyadicTree.leaves_pos _⟩) = d := by
      change leafScale d N (0,0) = d
      rw [leafScale,dyadic_length]
      simp [max_eq_left hd]
    rw [Finset.card_product,initialBound,h0]
    apply Nat.cast_le.mpr
    have hcard : Fintype.card (Fin k × Fin 3) = 3*k := by simp [mul_comm]
    have h₁ := posCover_card_le (show 0 < d*b/4 by positivity) hm z
    have h₂ := velCover_card_le (show 0 < b/4 by positivity) hm z
    rw [hcard] at h₁ h₂
    exact Nat.mul_le_mul h₁ h₂
  · intro a ha
    refine ⟨code a, Finset.mem_product.mpr ⟨?_,?_⟩,rfl⟩
    · exact posCover_mem (by positivity) hm z (x a) (fun i => by simpa [z] using (h a ha i).1)
    · exact velCover_mem (by positivity) hm z (v a) (fun i => by simpa [z] using (h a ha i).2)
  · intro a a' w _ _ hp hq
    have he := hp.trans hq.symm
    constructor
    · intro i
      exact (norm_sub_le_of_posGrid_eq (show 0 < d*b/4 by positivity) (congrArg Prod.fst he) i).trans
        (by linarith [mul_pos hd' hb'])
    · intro i
      exact (norm_sub_le_of_velGrid_eq (show 0 < b/4 by positivity) (congrArg Prod.snd he) i).trans
        (by linarith)

end
end NewtonI.Net
