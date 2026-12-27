import NewtonI.Pair.Jacobian
import CoulombR3.Section1.Secant

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Secant
noncomputable section
set_option maxHeartbeats 950000

open Pair
variable {N : ℝ} {y z : R3}
set_option maxRecDepth 3500

/-- Attractive signed matrix for (secantmatrix). -/
def matrix (N : ℝ) (y z : R3) := -secantMat N y z
lemma swap (N : ℝ) (y z : R3) : matrix N z y = matrix N y z :=
  congrArg Neg.neg (secantMat_swap _ _ _)
lemma reverse (N : ℝ) (y z : R3) : matrix N (-y) (-z) = matrix N y z :=
  congrArg Neg.neg (secantMat_neg _ _ _)

lemma difference (hn : 0 < N) (hy : 0 < ‖y‖) (hz : 0 < ‖z‖) :
    N⁻¹ • (gravity y - gravity z) = matrix N y z (y-z) := by
  change N⁻¹ • (-coulombK y - -coulombK z) = -(secantMat N y z (y-z))
  rw [← coulombK_sub_eq_secantMat hn.ne' (norm_pos_iff.mp hy) (norm_pos_iff.mp hz),
    smul_sub,smul_sub,smul_neg,smul_neg]
  abel

lemma bound (hn : 0 < N) (hy : 0 < ‖y‖) (hz : 0 < ‖z‖) :
    ‖matrix N y z‖ ≤ secantKernel 2 N ‖y‖ ‖z‖ := by
  rw [matrix,norm_neg]
  exact ContinuousLinearMap.opNorm_le_bound _ (by unfold secantKernel; positivity)
    (norm_secantMat_apply_le hn (norm_pos_iff.mp hy) (norm_pos_iff.mp hz))

theorem continuous {X : Type*} [TopologicalSpace X] {s : Set X} {f g : X → R3}
    (hn : 0 < N) (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hy : ∀ t ∈ s, 0 < ‖f t‖) (hz : ∀ t ∈ s, 0 < ‖g t‖) :
    ContinuousOn (fun t => matrix N (f t) (g t)) s := by
  have ha := hf.norm.inv₀ (fun t h => (hy t h).ne')
  have hb := hg.norm.inv₀ (fun t h => (hz t h).ne')
  have hc := (hf.norm.add hg.norm).inv₀ (fun t h => (add_pos (hy t h) (hz t h)).ne')
  have hn' := (((continuousOn_const (c:=N)).mul hf.norm).mul hg.norm).inv₀
    (fun t h => (mul_pos (mul_pos hn (hy t h)) (hz t h)).ne')
  have hd := hc.smul (hf.add hg)
  have hv := (((hc.smul ((ha.smul hf).add (hb.smul hg))).add
    (ha.smul (ha.smul hf))).add (hb.smul (hb.smul hg)))
  have h₀ := (innerSL ℝ (E:=R3)).continuous.comp_continuousOn hd
  have h₁ := ((StrongDual.smulRightL ℝ R3 R3).continuous.comp_continuousOn h₀).clm_apply hv
  have h₂ := (continuousOn_const (c:=(2:ℝ))).div (hf.norm.add hg.norm)
    (fun t h => (add_pos (hy t h) (hz t h)).ne')
  exact (hn'.smul ((h₂.smul (continuousOn_const (c:=ContinuousLinearMap.id ℝ R3))).sub h₁)).neg

theorem diagonal (hn : 0 < N) (hy : 0 < ‖y‖) :
    matrix N y y = -(N⁻¹ • DK y) := by
  have hv : (‖y‖+‖y‖)⁻¹ • (‖y‖⁻¹ • y + ‖y‖⁻¹ • y) +
      ‖y‖⁻¹ • ‖y‖⁻¹ • y + ‖y‖⁻¹ • ‖y‖⁻¹ • y = (3/‖y‖^2) • y := by
    simp only [smul_smul,← add_smul]
    congr 1
    field_simp
    ring
  have hd : (‖y‖+‖y‖)⁻¹ • (y+y) = ‖y‖⁻¹ • y := by
    rw [smul_add,← add_smul]
    congr 1
    field_simp
  rw [matrix,neg_inj]
  ext1 x
  change (N*‖y‖*‖y‖)⁻¹ • ((2/(‖y‖+‖y‖)) • x -
    ⟪(‖y‖+‖y‖)⁻¹ • (y+y),x⟫ • ((‖y‖+‖y‖)⁻¹ • (‖y‖⁻¹ • y + ‖y‖⁻¹ • y) +
      ‖y‖⁻¹ • ‖y‖⁻¹ • y + ‖y‖⁻¹ • ‖y‖⁻¹ • y)) = N⁻¹ • DK y x
  rw [hv,hd,real_inner_smul_left,DK_apply hy]
  simp only [smul_sub,smul_smul]
  congr 2 <;> field_simp; ring

end
end NewtonI.Secant
