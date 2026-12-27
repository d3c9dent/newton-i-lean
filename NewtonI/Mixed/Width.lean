import NewtonI.Mixed.Bounds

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

open Local
variable (S : Trial A) {J : Set ℝ}

lemma width_factor (s : R.Stopped) (h : R.G.isolated R.L e) :
    (2*S.traceK/(1/(R.C+1))) *
      (1+2*Real.log (1+R.G.Q e*R.P.s/R.G.p e)/(1/(R.C+1))) * Real.sqrt R.K ≤
    A.b^102*R.K^2 := by
  have h₁ := (R.sizes s).one
  have h₂ := R.pos_C
  have h₃ := S.traceK_pos
  have h₄ : Real.sqrt R.K ≤ R.K :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h₁,le_self_pow₀ h₁ (by decide)⟩
  simp only [one_div,div_inv_eq_mul]
  apply le_trans _ (R.width_poly S)
  have hi : 1+2*Real.log (1+R.G.Q e*R.P.s/R.G.p e)*(R.C+1) ≤ 1+4*R.C*(R.C+1) := by
    linarith only [mul_le_mul_of_nonneg_right (R.log_ratio s h) (show 0 ≤ R.C+1 by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) h₄
    (Real.sqrt_nonneg _) (by positivity)

lemma width_prefix (s : R.Stopped) (s' : S.Stopped) (a' : S.traceSize)
    (h : R.G.isolated R.L e) (f : Edge A.n) :
    (∫ t in R.commonSet S, (1+|t-R.G.τ e| / R.G.h e)*R.kernel S e f t) ≤
      A.b^102*R.K^2*Real.sqrt (R.G.w e*S.G.w f) := by
  have hh := R.common_zero S
  have hk := R.kernel_cont S e f (R.common_left S) (R.common_right S)
  have hn := R.pos_C
  have h₀ : 0 ≤ R.K := zero_le_one.trans (R.sizes s).one
  have hu := lemma_2_3_mixedpulse_width (r:=R.rad e) (r':=S.rad f) (k:=R.kernel S e f)
    R.nn (R.G.pp e) (R.G.QQ e) ((R.G.path e).scale_upper _ (R.G.path e).zero)
    (by positivity : 0 < 1/(R.C+1)) (R.G.nearest e) R.P.zero ⟨hh,min_le_left _ _⟩ hh
    (show (0:ℝ) ≤ 2 by norm_num) (S.traceK_pos).le h₀ (R.G.ww e).le (S.G.ww f).le
    (R.regular e).cont (R.on_iso s h) ((S.regular f).cont.mono (R.common_right S))
    (fun _ ht => (S.regular f).pos _ (R.common_right S ht))
    (hk.intervalIntegrable_of_Icc hh) (fun t _ => (R.width_form S e f t).le)
    (fun _ ht => S.whole_invr s' a' f (R.common_right S ht))
    (S.whole_imp s' f hh (min_le_right _ _)) ((R.sizes s).profiles _ h).base
  rw [intervalIntegral.integral_of_le hh,← integral_Icc_eq_integral_Ioc] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (R.width_factor S s h) (Real.sqrt_nonneg _))

theorem lemma_mixedpulse (s : R.Stopped) (s' : S.Stopped) (a' : S.traceSize)
    (h : R.G.isolated R.L e) (f : Edge A.n) (hj : J ⊆ R.commonSet S) :
    (∫ t in J, (1+|t-R.G.τ e| / R.G.h e)*R.kernel S e f t) ≤
      A.b^102*R.K^2*Real.sqrt (R.G.w e*S.G.w f) := by
  have hc := R.kernel_cont S e f (R.common_left S) (R.common_right S)
  have he : ContinuousOn (fun t => (1+|t-R.G.τ e| / R.G.h e)*R.kernel S e f t)
      (R.commonSet S) := (continuousOn_const.add ((continuousOn_id.sub
        continuousOn_const).abs.div_const _)).mul hc
  have hn := R.G.hh e
  exact (setIntegral_mono_set he.integrableOn_Icc (Eventually.of_forall fun t =>
    mul_nonneg (by positivity) (R.kernel_nonneg S e f t)) hj.eventuallySubset).trans
      (R.width_prefix S s s' a' h f)

end
end NewtonI.Physical.Trial
