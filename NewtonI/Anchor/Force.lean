import NewtonI.Predict.Paper

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval RealInnerProductSpace
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {N M R T S s t u v a a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
  {B : NewtonBackground} {f : R3 → R3} {z z' : PhasePoint}

abbrev Pair := PhasePoint × PhasePoint

def sep (z : Pair) := z.1.1 - z.2.1
def pairForce (N : ℝ) (x : R3) := N⁻¹ • gravity x

structure Cut (N ρ : ℝ) where
  force : R3 → R3
  K : ℝ≥0
  lip : LipschitzWith K force
  ok : ∀ x, ρ ≤ ‖x‖ → force x = pairForce N x

def truncate (pn : 0 < N) (p : 0 < ρ) : Cut N ρ := by
  refine ⟨fun x => N⁻¹ • Predict.core ρ x,⟨N⁻¹*(2/ρ^3),by positivity⟩,
    LipschitzWith.of_dist_le_mul fun x y => ?_, fun x hx => by rw [Predict.exterior hx,pairForce]⟩
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pn)]
  change _ ≤ N⁻¹*(2/ρ^3)*_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Predict.change_x p le_rfl _ _) (by positivity)

def clock (B : NewtonBackground) (t : ℝ) := min B.T (max 0 t)
lemma clock_mem (B : NewtonBackground) (t : ℝ) : clock B t ∈ Icc 0 B.T :=
  ⟨le_min B.hT.le (le_max_left ..),min_le_left ..⟩
lemma clock_eq (h : t ∈ Icc 0 B.T) : clock B t = t :=
  by rw [clock,max_eq_right h.1,min_eq_right h.2]
lemma clock_cont (B : NewtonBackground) : Continuous (clock B) :=
  continuous_const.min (continuous_const.max continuous_id)

def dyn (B : NewtonBackground) (f : R3 → R3) (t : ℝ) (z : Pair) : Pair :=
  ((z.1.2, B.E (clock B t) z.1.1 + f (sep z)), (z.2.2, B.E (clock B t) z.2.1 - f (sep z)))

namespace Cut
variable (F : Cut N ρ)
def lipC (B : NewtonBackground) := max 1 (B.L0 + 2*(F.K:ℝ))

lemma nonneg (B : NewtonBackground) : 0 ≤ F.lipC B := zero_le_one.trans (le_max_left ..)

lemma cont (B : NewtonBackground) : Continuous (fun p : ℝ × Pair => dyn B F.force p.1 p.2) := by
  have e : Continuous (fun p : ℝ × R3 => B.E (clock B p.1) p.2) :=
    B.hE_cont.comp_continuous ((clock_cont B).comp continuous_fst |>.prodMk continuous_snd)
      (fun p => ⟨clock_mem B _,trivial⟩)
  have h : Continuous (fun p : ℝ × Pair => F.force (sep p.2)) :=
    F.lip.continuous.comp (continuous_snd.fst.fst.sub continuous_snd.snd.fst)
  exact (continuous_snd.fst.snd.prodMk
    ((e.comp (continuous_fst.prodMk continuous_snd.fst.fst)).add h)).prodMk
    (continuous_snd.snd.snd.prodMk ((e.comp (continuous_fst.prodMk continuous_snd.snd.fst)).sub h))

lemma bound (B : NewtonBackground) (t : ℝ) (x y : Pair) :
    ‖dyn B F.force t x - dyn B F.force t y‖ ≤ F.lipC B * ‖x-y‖ := by
  have l := (norm_fst_le (x-y))
  have r := (norm_snd_le (x-y))
  have h : ‖sep x - sep y‖ ≤ 2*‖x-y‖ := by
    rw [sep,sep,sub_sub_sub_comm,two_mul]
    exact (norm_sub_le ..).trans (add_le_add ((norm_fst_le _).trans l) ((norm_fst_le _).trans r))
  have m := (F.lip.norm_sub_le (sep x) (sep y)).trans
    (mul_le_mul_of_nonneg_left h F.K.coe_nonneg)
  have v := le_mul_of_one_le_left (norm_nonneg (x-y)) (show 1 ≤ F.lipC B from le_max_left ..)
  have p := mul_le_mul_of_nonneg_right (show B.L0+2*(F.K:ℝ) ≤ F.lipC B from le_max_right ..)
    (norm_nonneg (x-y))
  have a := (B.hE_lip_global (clock B t) x.1.1 y.1.1).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans l) B.hL0)
  have b := (B.hE_lip_global (clock B t) x.2.1 y.2.1).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans r) B.hL0)
  simp only [dyn,Prod.mk_sub_mk,Prod.norm_def,max_le_iff] at *
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact v.1.2
  · rw [add_sub_add_comm]
    exact (norm_add_le ..).trans (by linarith only [a,p,m])
  · exact v.2.2
  · rw [sub_sub_sub_comm]
    exact (norm_sub_le ..).trans (by linarith only [b,p,m])
end Cut

end
end NewtonI.Anchor
