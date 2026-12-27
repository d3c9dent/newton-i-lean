import NewtonI.Secant.Trace
import NewtonI.Secant.Matrix

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}

variable (S : Trial A) {U V X Y : ℝ} {B D J : Set ℝ}

def kernel (e f : Edge A.n) (t : ℝ) :=
  secantKernel 2 R.N ((R.G.path e).r t) ((S.G.path f).r t)

lemma kernel_eq (e f : Edge A.n) (t : ℝ) :
    R.kernel S e f t = 2*(R.invR e t*(S.G.path f).i t + S.invR f t*(R.G.path e).i t) := by
  change 2/(R.N*((R.G.path e).r t)*((S.G.path f).r t)) * (R.invR e t+S.invR f t) =
    2*(R.invR e t*(R.N⁻¹*((S.G.path f).r t^2)⁻¹)+S.invR f t*(R.N⁻¹*((R.G.path e).r t^2)⁻¹))
  simp only [invR,div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

lemma kernel_nonneg (e f : Edge A.n) (t : ℝ) : 0 ≤ R.kernel S e f t := by
  rw [kernel_eq]
  exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    ((S.G.path f).i_nn _)) (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ((R.G.path e).i_nn _)))

lemma kernel_cont (e f : Edge A.n) (hr : J ⊆ R.P.J) (hs : J ⊆ S.P.J) :
    ContinuousOn (R.kernel S e f) J := by
  simp_rw [funext (R.kernel_eq S e f)]
  exact continuousOn_const.mul ((((R.c_invR e).mono hr).mul ((S.G.path f).ci.mono hs)).add
    (((S.c_invR f).mono hs).mul ((R.G.path e).ci.mono hr)))

lemma kernel_int (e f : Edge A.n) (hr : J ⊆ R.P.J) (hs : J ⊆ S.P.J) :
    IntegrableOn (R.kernel S e f) J := by
  have h₁ : R.P.J ∩ S.P.J = Icc 0 (min R.P.s S.P.s) := by rw [Prefix.J,Prefix.J,Icc_inter_Icc,max_self]
  have hc := R.kernel_cont S e f (J:=R.P.J ∩ S.P.J) inter_subset_left inter_subset_right
  rw [h₁] at hc
  exact hc.integrableOn_Icc.mono_set (h₁ ▸ subset_inter hr hs)

lemma partial_i (h : R.Trace e B U V) (hr : J ⊆ B) :
    R.N*(∫ t in J, (R.G.path e).i t) ≤ V :=
  (mul_le_mul_of_nonneg_left (setIntegral_mono_set ((R.G.path e).interval h.sub (R.G.path e).ci)
    (Eventually.of_forall (R.G.path e).i_nn)
    (Eventually.of_forall (fun _ hx => hr hx))) R.nn.le).trans h.impulse

lemma cross_bound (h : R.Trace e B U V) (g : S.Trace f D X Y)
    (hr : J ⊆ B) (hs : J ⊆ D) (hm : MeasurableSet J) :
    R.N*(∫ t in J, R.kernel S e f t) ≤ 2*(U*Y+X*V) := by
  have hi := (R.G.path e).interval (hr.trans h.sub) (R.G.path e).ci
  have hj := (S.G.path f).interval (hs.trans g.sub) (S.G.path f).ci
  have hb : (∫ t in J, R.kernel S e f t) ≤
      ∫ t in J, 2*(U*(S.G.path f).i t + X*(R.G.path e).i t) := by
    apply setIntegral_mono_on (R.kernel_int S e f (hr.trans h.sub) (hs.trans g.sub))
      (((hj.const_mul U).add (hi.const_mul X)).const_mul 2) hm
    intro t ht
    rw [R.kernel_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (h.inverse t (hr ht)) ((S.G.path f).i_nn t))
      (mul_le_mul_of_nonneg_right (g.inverse t (hs ht)) ((R.G.path e).i_nn t))) (by norm_num)
  rw [integral_const_mul,integral_add (hj.const_mul U) (hi.const_mul X),
    integral_const_mul U,integral_const_mul X] at hb
  apply (mul_le_mul_of_nonneg_left hb R.nn.le).trans
  rw [mul_left_comm R.N,mul_add R.N,mul_left_comm R.N U,mul_left_comm R.N X]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (S.partial_i g hs) h.nn)
    (mul_le_mul_of_nonneg_left (R.partial_i h hr) g.nn)) (by norm_num)

lemma actual_difference (e f : Edge A.n) (hr : t ∈ R.P.J) (hs : t ∈ S.P.J) :
    R.P.force e.l e.r t - S.P.force f.l f.r t =
      Secant.matrix R.N (R.P.y e.l e.r t) (S.P.y f.l f.r t)
        (R.P.y e.l e.r t - S.P.y f.l f.r t) := by
  rw [← Secant.difference R.nn (R.P.rr e.ne hr) (S.P.rr f.ne hs),
    gravity,gravity,smul_sub,smul_neg,smul_neg,force,force,pairForce,pairForce,neg_smul,neg_smul]
  rfl

end
end NewtonI.Physical.Trial
