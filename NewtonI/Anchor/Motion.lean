import NewtonI.Anchor.Height
import CoulombR3.Section3.KickCross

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

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment

def follow (B : NewtonBackground) (N R s : ℝ) (x : Pair) (t : ℝ) : Pair :=
  let u := run B N R s x (clock B t)
  (castPin t u.1,castPin t u.2)

lemma follow_cont (B : NewtonBackground) (N R : ℝ) :
    Continuous (fun p : (ℝ × Pair) × ℝ => follow B N R p.1.1 p.1.2 p.2) := by
  have c := run_cont B N R
  have m : Continuous fun p : (ℝ × Pair) × ℝ => min p.2 0 := continuous_snd.min continuous_const
  exact ((c.fst.fst.add (m.smul c.fst.snd)).prodMk c.fst.snd).prodMk
    ((c.snd.fst.add (m.smul c.snd.snd)).prodMk c.snd.snd)

lemma follow_eq (ht : t ∈ Icc 0 B.T) (N R s : ℝ) (x : Pair) :
    follow B N R s x t = run B N R s x t := by
  simp only [follow,clock_eq ht,cast_zero t ht.1]

lemma follow_at (ht : t ≤ B.T) (N R s : ℝ) (x : Pair) :
    follow B N R s x t = (castPin t (run B N R s x (pin t)).1,castPin t (run B N R s x (pin t)).2) := by
  rw [follow,clock,max_comm,min_eq_right (max_le ht B.hT.le)]
  rfl

structure Init (N ρ R : ℝ) (x : Pair) : Prop where
  pn : 0 < N
  pr : 0 < ρ
  big : 1 ≤ R
  phase : ‖x‖ ≤ R
  room : N⁻¹ * (1/ρ) ≤ R^2

def cap (B : NewtonBackground) (R : ℝ) := 2*R+2*B.Emax

lemma within (x₀ : Init N ρ R x) (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T) :
    height N ρ (run B N ρ s x t) ≤ cap B R := by
  have b := height_change x₀.pn x₀.pr (fun u h => run_deriv x₀.pn x₀.pr s x (uIcc_subset_Icc hs ht h))
  rw [begin_at hs,Real.norm_eq_abs] at b
  have z := (le_abs_self _).trans (b.trans (mul_le_of_le_one_right
    (by positivity [B.hEmax]) (duration hs ht)))
  have u := (norm_snd_le x.1).trans ((norm_fst_le x).trans x₀.phase)
  have v := (norm_snd_le x.2).trans ((norm_snd_le x).trans x₀.phase)
  have w := mul_nonneg (inv_nonneg.mpr x₀.pn.le) (Predict.potential_nn x₀.pr (sep x))
  have e := hsq x₀.pn x₀.pr x
  unfold hamiltonian at e
  have h : height N ρ x ^ 2 ≤ (2*R)^2 := by
    have room := x₀.room
    simp only [div_eq_mul_inv (2:ℝ) ρ,div_eq_mul_inv (1:ℝ) ρ] at room e
    linarith only [sq_le_sq' ((neg_nonpos.mpr (zero_le_one.trans x₀.big)).trans (norm_nonneg _)) u,
      sq_le_sq' ((neg_nonpos.mpr (zero_le_one.trans x₀.big)).trans (norm_nonneg _)) v,
      one_le_pow₀ x₀.big (n:=2), e,w,room]
  unfold cap
  linarith only [z,le_of_sq_le_sq h (by positivity [x₀.big])]

lemma norm_travel {f g : ℝ → R3} (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T)
    (d : ∀ t ∈ Icc 0 B.T, HasDerivAt f (g t) t)
    (v : ∀ t ∈ Icc 0 B.T, ‖g t‖ ≤ M) (nn : 0 ≤ M) : ‖f t‖ ≤ ‖f s‖+M := by
  have h := (convex_Icc (0:ℝ) B.T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=g) (fun t h => (d t h).hasDerivWithinAt) v hs ht
  exact (norm_le_norm_sub_add _ (f s)).trans (by
    rw [add_comm]; exact add_le_add le_rfl
      (h.trans (mul_le_of_le_one_right nn (duration hs ht))))

lemma bounded_run (x₀ : Init N ρ R x) (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T) :
    ‖run B N ρ s x t‖ ≤ R+2*cap B R := by
  have rc := (zero_le_one' ℝ).trans x₀.big
  have nn : 0 ≤ 2*cap B R := by unfold cap;positivity [B.hEmax]
  have v (t : ℝ) (h : t ∈ Icc 0 B.T) :=
    mul_le_mul_of_nonneg_left (within x₀ hs h) (by norm_num : (0:ℝ) ≤ 2)
  have l (t) (h : t ∈ Icc 0 B.T) := (speeds x₀.pn x₀.pr _).1.trans (v t h)
  have r (t) (h : t ∈ Icc 0 B.T) := (speeds x₀.pn x₀.pr _).2.trans (v t h)
  have u := norm_travel hs ht (fun _ m => (run_deriv x₀.pn x₀.pr s x m).x₁) l nn
  have w := norm_travel hs ht (fun _ m => (run_deriv x₀.pn x₀.pr s x m).x₂) r nn
  rw [begin_at hs] at u w
  refine max_le (max_le ?_ ((l _ ht).trans (le_add_of_nonneg_left rc)))
    (max_le ?_ ((r _ ht).trans (le_add_of_nonneg_left rc)))
  · exact u.trans (add_le_add ((norm_fst_le x.1).trans ((norm_fst_le x).trans x₀.phase)) le_rfl)
  exact w.trans (add_le_add ((norm_fst_le x.2).trans ((norm_snd_le x).trans x₀.phase)) le_rfl)

def phaseCap (B : NewtonBackground) (R : ℝ) := 2*(R+2*cap B R)

theorem bounded_follow (x₀ : Init N ρ R x) (hs : s ∈ Icc 0 B.T) (l : -1 ≤ t) :
    ‖follow B N ρ s x t‖ ≤ phaseCap B R := by

  have u := bounded_run x₀ hs (clock_mem B t)
  exact max_le ((cast_one l _).trans (mul_le_mul_of_nonneg_left
    ((norm_fst_le _).trans u) (by norm_num)))
    ((cast_one l _).trans (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans u) (by norm_num)))

end
end NewtonI.Anchor

