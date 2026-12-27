import NewtonI.Secant.Rough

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

def excessPair (e : Edge A.n) (t : ℝ) := R.surplus e.l t + R.surplus e.r t
lemma c_pair (e : Edge A.n) : ContinuousOn (R.excessPair e) R.P.J :=
  (R.c_over e.l).add (R.c_over e.r)
lemma bounded_pair (e : Edge A.n) (t : ℝ) :
    ‖R.P.v e.l e.r t‖ ≤ 2*R.Cvel+R.excessPair e t := by
  apply (norm_sub_le (R.P.V e.l t) (R.P.V e.r t)).trans
  unfold excessPair
  linarith only [R.speed_over e.l t,R.speed_over e.r t]

lemma paid_pair (s : R.Stopped) (a : R.traceSize) (e : Edge A.n) {B : Set ℝ}
    (h : B ⊆ R.P.J) : (∫ t in B, R.excessPair e t) ≤ 24*R.N⁻¹ := by
  unfold excessPair
  rw [integral_add ((R.c_over _).integrableOn_Icc.mono_set h)
    ((R.c_over _).integrableOn_Icc.mono_set h)]
  linarith only [R.part_over s a.1.1 e.l h,R.part_over s a.1.1 e.r h]

lemma change_weak (e : Edge A.n) (x : ℝ) (hh : R.invR e x ≤ R.invR e t) :
    R.changeR e x ≤ 2*R.Cvel*(R.N*(R.G.path e).i x) +
      (R.invR e t)^2*R.excessPair e x := by
  rw [← R.inv_sq]
  apply (R.change_bound e x).trans
  apply (mul_le_mul_of_nonneg_right (R.bounded_pair e x) (sq_nonneg _)).trans
  rw [add_mul,mul_comm (R.excessPair e x)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (inv_nonneg.mpr (norm_nonneg _)) hh 2) (add_nonneg (R.over_nn _ _) (R.over_nn _ _)))

lemma absorb_weak (s : R.Stopped) (a : R.traceSize) (h : ¬ R.G.isolated R.L e)
    (hu : u ∈ R.P.J) (ht : t ∈ R.P.J) (hl : u ≤ t)
    (hm : ∀ x ∈ Icc u t, R.invR e x ≤ R.invR e t) :
    R.invR e t ≤ 2*(R.invR e u + 2*R.Cvel*(R.N*∫ x in Icc u t, (R.G.path e).i x)) := by
  have hs : Icc u t ⊆ R.P.J := Icc_subset_Icc hu.1 ht.2
  have f : IntegrableOn (fun x => 2*R.Cvel*(R.N*(R.G.path e).i x)) (Icc u t) volume :=
    (((R.G.path e).interval hs (R.G.path e).ci).const_mul _).const_mul _
  have g : IntegrableOn (fun x => (R.invR e t)^2*R.excessPair e x) (Icc u t) volume :=
    ((R.c_pair e).integrableOn_Icc.mono_set hs).const_mul _
  have hh := setIntegral_mono_on ((R.c_changeR e).integrableOn_Icc.mono_set hs)
    (f.add g) measurableSet_Icc (fun x hx => R.change_weak e x (hm x hx))
  simp only [Pi.add_apply] at hh
  rw [integral_add f g,integral_const_mul,integral_const_mul,integral_const_mul ((R.invR e t)^2),
    R.increment_inv e hu ht hl] at hh
  have hp : 0 < R.invR e t := inv_pos.mpr (R.P.rr e.ne ht)
  have hi : (R.invR e t)^2*(24*R.N⁻¹) ≤ R.invR e t/2 := by
    have hn := R.nn
    rw [← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ hn (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right (R.absorb s a h ht) hp.le]
  linarith only [hh,(mul_le_mul_of_nonneg_left (R.paid_pair s a e hs)
    (sq_nonneg (R.invR e t))).trans hi]

lemma weak_mono (s : R.Stopped) (a : R.traceSize) (h : ¬ R.G.isolated R.L e)
    (hu : u ∈ R.P.J) (ht : t ∈ R.P.J) (hl : u ≤ t) :
    R.invR e t ≤ 2*(R.invR e u + 2*R.Cvel*(R.N*∫ x in Icc u t, (R.G.path e).i x)) := by
  have hs : Icc u t ⊆ R.P.J := Icc_subset_Icc hu.1 ht.2
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl)
    ((R.c_invR e).mono hs)
  apply le_trans (hmax (right_mem_Icc.mpr hl))
  apply (R.absorb_weak s a h hu (hs hz) hz.1 (fun _ hx => hmax (Icc_subset_Icc_right hz.2 hx))).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set ((R.G.path e).interval hs (R.G.path e).ci)
      (Eventually.of_forall (R.G.path e).i_nn) (Eventually.of_forall fun _ hx =>
        Icc_subset_Icc_right hz.2 hx)) R.nn.le) (mul_pos (by norm_num) R.vel_pos).le))
    (by norm_num)

end
end NewtonI.Physical.Trial
