import NewtonI.Tube.Joint
import NewtonI.Tube.Exit

/-! Newton-I (tubesmall) and (relativedifference). Any history staying
in the stated initial budget satisfies the stability bound until its
own endpoint, in either direction. -/
open Set Function
open scoped RealInnerProductSpace
namespace NewtonI.Tube
open Binary
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3300

@[irreducible] def thickness (b : ℝ) (p j : ℕ) := (b^(j*p))⁻¹

namespace Model
variable (A : Model) {s t e f d : ℝ} {U V : History}
abbrev δ (j : ℕ) := thickness A.b A.p₁ j
lemma δ_pos (j : ℕ) : 0 < A.δ j := by rw [δ,thickness]; exact inv_pos.mpr (pow_pos A.bp _)
lemma δ1 (j : ℕ) : A.δ j ≤ 1 := by rw [δ,thickness]; exact inv_le_one_of_one_le₀ (one_le_pow₀ A.b1)
lemma δ_step (j : ℕ) : A.b^A.p₁ * A.δ (j+1) = A.δ j := by
  have hp := A.bp
  rw [δ,δ,thickness,thickness,Nat.succ_mul,pow_add,mul_inv,mul_left_comm,mul_inv_cancel₀
    (pow_pos hp _).ne',mul_one]
lemma δ_lt (j : ℕ) : A.δ (j+1) < A.δ j := by
  rw [← A.δ_step j]
  exact lt_mul_of_one_lt_left (A.δ_pos _) (one_lt_pow₀ (by linarith [A.large])
    (by have := A.hundred; omega))
lemma δ_small : A.δ 3 ≤ radius A.b :=
  by rw [δ,thickness]; exact inv_anti₀ (pow_pos A.bp _) (pow_le_pow_right₀ A.b1 (by have := A.hundred; omega))

lemma neighborhood (h : ∀ u ∈ uIcc s t, U.gap A.ref u ≤ A.δ 3) : A.close U s t :=
  fun u hu => (U.y_le A.ref u).trans ((h u hu).trans A.δ_small)

theorem stability (h : Solves A.D U s t e) (h₀ : U.gap A.ref s + e/A.S ≤ A.δ 5) :
    ∀ u ∈ uIcc s t, U.gap A.ref u ≤ A.b^A.p₁*(U.gap A.ref s + e/A.S) := by
  have hr := A.ref_solves h.start h.finish
  have h₁ : U.gap A.ref s ≤ A.δ 3 :=
    (le_add_of_nonneg_right (div_nonneg h.nn A.sp.le)).trans
      ((h₀.trans (A.δ_lt 4).le).trans (A.δ_lt 3).le)
  have h₂ := mul_le_mul_of_nonneg_left h₀ (pow_nonneg A.bp.le A.p₁)
  rw [A.δ_step 4] at h₂
  refine prevent_exit (h.gap hr) h₁ (h₂.trans_lt (A.δ_lt 3)) ?_
  intro u hu hz
  simpa only [add_zero] using A.joint (h.restrict hu) (hr.restrict hu)
    (A.neighborhood hz) (A.ref_close s u)

theorem remains (h : Solves A.D U s t e) (h₀ : U.gap A.ref s + e/A.S ≤ A.δ 5) :
    ∀ u ∈ uIcc s t, U.gap A.ref u ≤ A.δ 4 := by
  intro u hu
  apply (A.stability h h₀ u hu).trans
  rw [← A.δ_step 4]
  exact mul_le_mul_of_nonneg_left h₀ (pow_nonneg A.bp.le _)

theorem difference (h : Solves A.D U s t e) (h' : Solves A.D V s t f)
    (hu : ∀ u ∈ uIcc s t, U.gap A.ref u ≤ A.δ 3)
    (hv : ∀ u ∈ uIcc s t, V.gap A.ref u ≤ A.δ 3)
    (hd : ∀ u ∈ uIcc s t, ‖U.c u-V.c u‖ ≤ d) :
    ∀ u ∈ uIcc s t, A.S*U.relGap V u ≤ A.b^A.p₁*(A.S*U.relGap V s+max e f+A.S*d) := by
  intro u hw
  have hi := uIcc_subset_uIcc_left hw
  exact A.relative (h.restrict hw) (h'.restrict hw)
    (A.neighborhood (fun _ hw' => hu _ (hi hw'))) (A.neighborhood (fun _ hw' => hv _ (hi hw')))
    (fun _ hw' => hd _ (hi hw'))

end Model
end
end NewtonI.Tube
