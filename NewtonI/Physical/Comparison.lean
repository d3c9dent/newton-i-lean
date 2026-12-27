import NewtonI.Physical.Centre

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

open Binary Tube
lemma split_phase {S : ℝ} (hs : 0 < S) (z w : Two) (l : Fin 2) :
    ‖z l-w l‖ ≤ ‖centre z-centre w‖ + S/2*‖relative S z-relative S w‖ := by
  have aux (x : Two) : (S/2) • relative S x = (1/2:ℝ) • (x 0-x 1) := by
    rw [relative_eq,smul_smul,show S/2*S⁻¹ = 1/2 by field_simp]
  have h : S/2*‖relative S z-relative S w‖ =
      ‖(S/2) • (relative S z-relative S w)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ S/2)]
  rw [h]
  fin_cases l
  · apply le_trans _ (norm_add_le _ _)
    apply le_of_eq
    congr 1
    rw [smul_sub,aux,aux,centre_eq,centre_eq]
    change z 0-w 0 = _
    module
  · apply le_trans _ (norm_sub_le _ _)
    apply le_of_eq
    congr 1
    rw [smul_sub,aux,aux,centre_eq,centre_eq]
    change z 1-w 1 = _
    module

variable {e : ℝ}
lemma physical_relative (hv : select i j P.x ∈ A.valid) (hc : P.Controlled i j e)
    (he : e/A.S ≤ A.δ) (ht : t ∈ P.J) :
    A.S*(P.actual i j).gap (P.ref i j) t ≤ A.b^A.p*e := by
  have hs : 0 < A.S := A.D.hs
  apply (mul_le_mul_of_nonneg_left (P.tracking hv hc he ht) hs.le).trans_eq
  field_simp

/-- Each member in physical phase space, with no inverse S in the error. -/
theorem tracked_members (hv : select i j P.x ∈ A.valid) (hc : P.Controlled i j e)
    (he : e/A.S ≤ A.δ) (ht : t ∈ P.J) (l : Fin 2) :
    ‖P.two i j t l - A.D.trace (select i j P.x) t l‖ ≤ (3+A.H)*A.b^A.p*e := by
  have h : Solves A.D (P.actual i j) 0 P.s e := (P.members hc).solves A.scale
  have h' : Solves A.D (P.ref i j) 0 P.s 0 :=
    A.arc_solves hv A.D.zero ⟨P.origin,P.duration⟩
  have hn := h.nn
  have hp := pow_pos A.bp A.p
  have hrel : ∀ t ∈ P.J, A.S*‖(P.actual i j).y t - (P.ref i j).y t‖ ≤ A.b^A.p*e :=
    fun _ hu => (mul_le_mul_of_nonneg_left ((P.actual i j).y_le (P.ref i j) _) A.D.hs.le).trans
      (P.physical_relative hv hc he hu)
  have hcen := centre_stability (A:=A) P.origin h h' (P.actual_zero i j)
    (mul_nonneg hp.le hn) hrel ht
  have hf : A.S*(P.actual i j).relGap (P.ref i j) t ≤ A.b^A.p*e :=
    (mul_le_mul_of_nonneg_left ((P.actual i j).rel_le (P.ref i j) t) A.D.hs.le).trans
      (P.physical_relative hv hc he ht)
  apply (split_phase A.D.hs _ _ _).trans
  change (P.actual i j).cenGap (P.ref i j) t + A.S/2*(P.actual i j).relGap (P.ref i j) t ≤ _
  linarith only [hcen,hf,le_mul_of_one_le_left hn (one_le_pow₀ A.b1 (n:=A.p)),hn]

end Prefix

end
end NewtonI.Physical
