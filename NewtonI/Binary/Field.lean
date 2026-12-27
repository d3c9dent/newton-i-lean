import NewtonI.Pair.Physical
import NewtonI.VP.Kernel
import NewtonI.Volume.Transport

/-! Newton-I §1.3. A globally Lipschitz continuation is used only to
measure first hits. Up to that hit it agrees with the exact attractive
two-body comparison, including the whole mutual term. -/
open MeasureTheory Set Function Filter
open scoped Topology
open CoulombR3.Section1
namespace NewtonI.Binary
open Particles
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192
abbrev Two := State 2

variable {S R : ℝ}

lemma gravity_scale (h : 0 < S) (x : R3) :
    gravity (S • x) = (S^2)⁻¹ • gravity x := by
  unfold gravity coulombK
  rw [norm_smul,Real.norm_of_nonneg h.le,smul_smul,smul_neg,smul_smul]
  congr 2
  rw [mul_pow,mul_inv_rev]
  field_simp

def cut (R : ℝ) (y : R3) := (R^2)⁻¹ • VP.outer (R⁻¹ • y)

lemma cut_neg (R : ℝ) (x : R3) : cut R (-x) = -cut R x := by
  simp [cut,VP.outer,smul_neg]

lemma cut_exact (hr : 0 < R) {y : R3} (h : R ≤ ‖y‖) : cut R y = gravity y := by
  have h1 : 1 ≤ ‖R⁻¹ • y‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),inv_mul_eq_div,
      le_div_iff₀ hr,one_mul]
    exact h
  have he : VP.outer (R⁻¹ • y) = gravity (R⁻¹ • y) := by
    simp only [VP.outer,VP.coeff,gravity,coulombK,max_eq_right h1]
  rw [cut,he,gravity_scale (by positivity : 0 < R⁻¹),smul_smul,inv_pow,inv_inv,
    inv_mul_cancel₀ (by positivity),one_smul]

theorem cut_lip (hr : 0 < R) (x y : R3) :
    ‖cut R x - cut R y‖ ≤ 2/(R^3) * ‖x-y‖ := by
  rw [cut,cut,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (R^2)⁻¹)]
  apply (mul_le_mul_of_nonneg_left (VP.outer_lip _ _) (by positivity : 0 ≤ (R^2)⁻¹)).trans
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹)]
  exact le_of_eq (by field_simp)

lemma cut_cont (hr : 0 < R) : Continuous (cut R) := by
  have h : LipschitzWith ⟨2/R^3,by positivity⟩ (cut R) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm,dist_eq_norm]; exact cut_lip hr _ _
  exact h.continuous

def mutualForce (S R : ℝ) (p : R3) := S • cut R (S⁻¹ • p)
lemma mutualForce_lip (hs : 0 < S) (hr : 0 < R) (p q : R3) :
    ‖mutualForce S R p - mutualForce S R q‖ ≤ 2/(R^3)*‖p-q‖ := by
  rw [mutualForce,mutualForce,← smul_sub,norm_smul,Real.norm_of_nonneg hs.le]
  apply (mul_le_mul_of_nonneg_left (cut_lip hr _ _) hs.le).trans
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ S⁻¹)]
  exact le_of_eq (by field_simp)

lemma mutualForce_exact (hs : 0 < S) (hr : 0 < R) {p : R3} (h : R ≤ ‖S⁻¹ • p‖) :
    mutualForce S R p = S^3 • gravity p := by
  rw [mutualForce,cut_exact hr h,gravity_scale (by positivity : 0 < S⁻¹),smul_smul,inv_pow,
    inv_inv,show S*S^2 = S^3 by ring]

def partner (i : Fin 2) := 1-i
def force (B : NewtonBackground) (S R : ℝ) (t : ℝ) (p : Config 2) (i : Fin 2) :=
  mutualForce S R (p i - p (partner i)) + B.E t (p i)
def field (B : NewtonBackground) (S R : ℝ) := vector (force B S R)

variable (B : NewtonBackground)
theorem force_meas (hr : 0 < R) (S t : ℝ) : Measurable (force B S R t) := by
  apply Measurable.of_eval
  intro i
  have he : LipschitzWith ⟨B.L0,B.hL0⟩ (B.E t) := LipschitzWith.of_dist_le_mul
    (fun x y => by rw [dist_eq_norm,dist_eq_norm]; exact B.hE_lip_global _ _ _)
  have h := cut_cont hr
  unfold force mutualForce
  exact (((h.measurable.comp (((measurable_pi_apply i).sub
    (measurable_pi_apply (partner i))).const_smul S⁻¹))).const_smul S).add
      (he.continuous.measurable.comp (measurable_pi_apply i))

theorem field_cont (hr : 0 < R) (S : ℝ) {z : ℝ → Two} (hz : ContinuousOn z (Icc 0 B.T)) :
    ContinuousOn (fun t => field B S R t (z t)) (Icc 0 B.T) := by
  have hp (i : Fin 2) : ContinuousOn (fun t => (z t i).1) (Icc 0 B.T) :=
    ((continuous_apply i).comp_continuousOn hz).fst
  apply continuousOn_pi.mpr
  intro i
  have he : ContinuousOn (fun t => B.E t (z t i).1) (Icc 0 B.T) :=
    B.hE_cont.comp (continuousOn_id.prodMk (hp i)) (fun _ h => ⟨h,trivial⟩)
  have hd : ContinuousOn (fun t => (z t i).1 - (z t (partner i)).1) (Icc 0 B.T) :=
    (hp i).sub (hp _)
  have hm : ContinuousOn (fun t => mutualForce S R ((z t i).1 - (z t (partner i)).1)) (Icc 0 B.T) :=
    (continuousOn_const (c:=S)).smul
      ((cut_cont hr).comp_continuousOn ((continuousOn_const (c:=S⁻¹)).smul hd))
  have hv : ContinuousOn (fun t => (z t i).2) (Icc 0 B.T) :=
    ((continuous_apply i).comp_continuousOn hz).snd
  exact fun t ht => (hv t ht).prodMk ((hm t ht).add (he t ht))

def L (B : NewtonBackground) (R : ℝ) := 1 + 4/R^3 + B.L0
lemma L_nn (hr : 0 < R) : 0 ≤ L B R := by have := B.hL0; unfold L; positivity

theorem field_lip (hs : 0 < S) (hr : 0 < R) (t : ℝ) (x y : Two) :
    ‖field B S R t x - field B S R t y‖ ≤ L B R * ‖x-y‖ := by
  have h0 := B.hL0
  have hL := L_nn B hr
  have hd (i : Fin 2) : ‖(x i).1 - (y i).1‖ ≤ ‖x-y‖ :=
    (norm_fst_le (x i-y i)).trans (norm_le_pi_norm (x-y) i)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply,Prod.norm_def]
  refine max_le ?_ ?_
  · apply ((norm_snd_le (x i - y i)).trans (norm_le_pi_norm (x-y) i)).trans
    exact le_mul_of_one_le_left (norm_nonneg _) (by unfold L; linarith [show 0 ≤ 4/R^3 by positivity])
  · change ‖(mutualForce S R ((x i).1-(x (partner i)).1) + B.E t (x i).1) -
      (mutualForce S R ((y i).1-(y (partner i)).1) + B.E t (y i).1)‖ ≤ _
    rw [add_sub_add_comm]
    apply (norm_add_le _ _).trans
    apply (add_le_add (mutualForce_lip hs hr _ _) (B.hE_lip_global _ _ _)).trans
    rw [sub_sub_sub_comm]
    apply (add_le_add (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hd i) (hd (partner i)))) (by positivity : 0 ≤ 2/R^3))
        (mul_le_mul_of_nonneg_left (hd i) h0)).trans
    unfold L
    simp only [div_eq_mul_inv]
    linarith [norm_nonneg (x-y)]

end
end NewtonI.Binary
