import NewtonI.Repeat.Peak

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

abbrev nearestGap (e f : Edge A.n) (t : ℝ) :=
  min |t-R.G.τ e| |t-S.G.τ f|

lemma near_estimate (e f : Edge A.n) (ht : t ∈ R.commonSet S) :
    R.nearestGap S e f t*R.kernel S e f t ≤ 4*(R.firstD e t + S.firstD f t) := by
  have hh := R.kernel_D S e f ht
  have h₁ := (R.G.path e).D_nn (R.common_left S ht)
  have h₂ := (S.G.path f).D_nn (R.common_right S ht)
  apply (mul_le_mul_of_nonneg_left hh
    (le_min (abs_nonneg _) (abs_nonneg _) : 0 ≤ R.nearestGap S e f t)).trans
  rw [mul_left_comm,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) h₁)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) h₂)) (by norm_num)

/-- The two passage times may be different. -/
theorem two_mixed (s : R.Stopped) (s' : S.Stopped) (h : R.passing e) (g : S.passing f)
    (hm : MeasurableSet J) (hs : J ⊆ R.commonSet S) :
    R.repetition S e f ≤ 13940168*((1+R.G.θ e)*(1+S.G.θ f)) ∧
    (∫ t in J, R.nearestGap S e f t*R.kernel S e f t) ≤
      27648016*(1+R.logPlus e+S.logPlus f) := by
  refine ⟨by convert R.rep_passages S s s' h g using 1; norm_num,?_⟩
  have hc := R.kernel_cont S e f (R.common_left S) (R.common_right S)
  have hl : ContinuousOn (fun t => R.nearestGap S e f t*R.kernel S e f t) (R.commonSet S) :=
    (((continuousOn_id.sub continuousOn_const).abs).inf
      ((continuousOn_id.sub continuousOn_const).abs)).mul hc
  have hi := hs.trans (R.common_left S)
  have hj := hs.trans (R.common_right S)
  have hf := R.int_firstD e hi
  have hg := S.int_firstD f hj
  apply (setIntegral_mono_on (hl.integrableOn_Icc.mono_set hs) ((hf.add hg).const_mul 4) hm
    (fun _ hx => R.near_estimate S e f (hs hx))).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hf hg]
  linarith only [R.firstD_bound s h hi,S.firstD_bound s' g hj,
    show 0 ≤ R.logPlus e from le_max_left _ _,show 0 ≤ S.logPlus f from le_max_left _ _]

end
end NewtonI.Physical.Trial
