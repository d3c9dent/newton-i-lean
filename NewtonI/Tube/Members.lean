import NewtonI.Tube.Stability

/-! The physical per-member primitive hypothesis implies the scaled
one. The primitive itself need not have a continuous derivative. -/
open Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Tube
open Binary Particles Pair
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 8192
variable {D : Setup} {n : ℕ} {s t e : ℝ}
    {z : ℝ → Two} {p : ℝ → Fin 2 → R3}

structure Members (D : Setup) (n : ℕ) (z : ℝ → Two) (p : ℝ → Fin 2 → R3) (s t e : ℝ) : Prop where
  start : s ∈ Icc 0 D.B.T
  finish : t ∈ Icc 0 D.B.T
  reset : ∀ i, p s i = 0
  prim : ∀ i, ContinuousOn (fun u => p u i) (uIcc s t)
  bound : ∀ u ∈ uIcc s t, ∀ i, ‖p u i‖ ≤ e
  dx : ∀ u ∈ uIcc s t, ∀ i, HasDerivWithinAt (fun v => (z v i).1) (z u i).2 (uIcc s t) u
  dv : ∀ u ∈ uIcc s t, ∀ i, HasDerivWithinAt (fun v => (z v i).2 - p v i)
    ((n:ℝ)⁻¹ • gravity (diff (z u) i (partner i))+D.B.E u (z u i).1) (uIcc s t) u

def physical (S : ℝ) (z : ℝ → Two) (p : ℝ → Fin 2 → R3) : History where
  y u := relX S (z u)
  v u := relU S (z u)
  c u := meanX (z u)
  a u := meanU (z u)
  er u := S⁻¹ • (p u 0 - p u 1)
  ec u := (1/2:ℝ) • (p u 0 + p u 1)

lemma scaled_mutual (hs : D.S = scale n) (z : Two) :
    D.S⁻¹ • ((n:ℝ)⁻¹ • gravity (diff z 0 1)) = gravity (relX D.S z) := by
  have hp := D.hs
  rw [relX,gravity_scale (inv_pos.mpr hp),smul_smul,← scale_cube,← hs,inv_pow,inv_inv]
  rw [show D.S⁻¹ * D.S^3 = D.S^2 by field_simp]
  rfl

lemma reverse_mutual (z : Two) :
    gravity (diff z 1 0) = -gravity (diff z 0 1) := by
  change gravity ((z 1).1-(z 0).1) = -gravity ((z 0).1-(z 1).1)
  rw [← neg_sub,gravity_neg]

namespace Members
variable (m : Members D n z p s t e)
include m

lemma centered {u : ℝ} (hu : u ∈ uIcc s t) :
    HasDerivWithinAt (fun v => (physical D.S z p).a v-(physical D.S z p).ec v)
      ((physical D.S z p).J D u) (uIcc s t) u := by
  have hd := ((m.dv u hu 0).add (m.dv u hu 1)).const_smul (1/2:ℝ)
  have he (v : ℝ) : (physical D.S z p).a v-(physical D.S z p).ec v =
      (1/2:ℝ) • (((z v 0).2-p v 0)+((z v 1).2-p v 1)) := by
    simp only [physical,meanU]; module
  refine (hd.congr (fun v _ => he v) (he u)).congr_deriv ?_
  change (1/2:ℝ) • (((n:ℝ)⁻¹ • gravity (diff (z u) 0 1)+_) +
    ((n:ℝ)⁻¹ • gravity (diff (z u) 1 0)+_)) = meanField D.B D.S u (relX D.S (z u)) (meanX (z u))
  rw [meanField,D.plus,D.minus,reverse_mutual,smul_neg]
  abel_nf

lemma relative (hs : D.S = scale n) {u : ℝ} (hu : u ∈ uIcc s t) :
    HasDerivWithinAt (fun v => (physical D.S z p).v v-(physical D.S z p).er v)
      ((physical D.S z p).R D u) (uIcc s t) u := by
  have hd := ((m.dv u hu 0).sub (m.dv u hu 1)).const_smul D.S⁻¹
  have he (v : ℝ) : (physical D.S z p).v v-(physical D.S z p).er v =
      D.S⁻¹ • (((z v 0).2-p v 0)-((z v 1).2-p v 1)) := by
    simp only [physical,relU]; module
  refine (hd.congr (fun v _ => he v) (he u)).congr_deriv ?_
  change D.S⁻¹ • (((n:ℝ)⁻¹ • gravity (diff (z u) 0 1)+_) -
    ((n:ℝ)⁻¹ • gravity (diff (z u) 1 0)+_)) =
      acceleration 1 (relX D.S (z u)) (tide D.B D.S u (relX D.S (z u)) (meanX (z u)))
  rw [tide,D.plus,D.minus,reverse_mutual,smul_neg,smul_sub,smul_add,smul_add,
    smul_neg D.S⁻¹,scaled_mutual hs,gravity,acceleration]
  module

theorem solves (hs : D.S = scale n) : Solves D (physical D.S z p) s t e := by
  refine ⟨m.start,m.finish,by simp [physical,m.reset],by simp [physical,m.reset],
    ((m.prim 0).sub (m.prim 1)).const_smul D.S⁻¹,((m.prim 0).add (m.prim 1)).const_smul (1/2:ℝ),
    ?_,?_,?_,?_,fun _ => m.relative hs,fun _ => m.centered⟩
  · intro u hu
    simp only [physical,norm_scale D.hs]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ D.hs.le
    linarith [norm_sub_le (p u 0) (p u 1),m.bound u hu 0,m.bound u hu 1]
  · intro u hu
    simp only [physical,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [norm_add_le (p u 0) (p u 1),m.bound u hu 0,m.bound u hu 1]
  · exact fun u hu => ((m.dx u hu 0).sub (m.dx u hu 1)).const_smul D.S⁻¹
  · exact fun u hu => ((m.dx u hu 0).add (m.dx u hu 1)).const_smul (1/2:ℝ)

end Members
end
end NewtonI.Tube
