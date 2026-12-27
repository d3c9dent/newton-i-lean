import NewtonI.Repeat.Minimum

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

lemma I_at (s : R.Stopped) (h : R.passing e) {q L : ℝ}
    (hq : R.G.Q e ≤ q) (hl : R.G.θ e ≤ L) :
    (R.G.path e).I ≤ 28802*q*L := by
  have hn := (R.G.QQ e).trans_le hq
  exact (R.incident_I s h).trans (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num))
    ((min_le_left _ _).trans hl) (le_min (R.G.θ_pos e).le (Real.sqrt_nonneg _)) (by positivity))

lemma rep_highQ (s : R.Stopped) (s' : S.Stopped) (h : R.passing e) (g : S.passing f)
    (hq : S.G.Q f ≤ R.G.Q e) :
    R.repetition S e f ≤ (484*28802)*((1+R.G.θ e)*(1+S.G.θ f)) := by
  let L := (1+R.G.θ e)*(1+S.G.θ f)
  have hp := R.G.θ_pos e
  have hr := S.G.θ_pos f
  have ha : R.G.θ e ≤ L := by unfold L; nlinarith
  have hb : S.G.θ f ≤ L := by unfold L; nlinarith
  have hL := hp.trans_le ha
  have hu := R.G.QQ e
  have h₁ := R.I_at s h (le_refl _) ha
  have h₂ := S.I_at s' g hq hb
  have h₃ := Real.sqrt_le_iff.mpr ⟨show 0 ≤ 28802*R.G.Q e*L by positivity,
    (mul_le_mul h₁ h₂ (S.G.path f).I_nn (by positivity)).trans_eq (sq _).symm⟩
  apply (R.moment_le S e f (R.G.τ e)).trans
  apply (R.one_tau S s h f measurableSet_Icc Subset.rfl).trans
  rw [div_le_iff₀ hu]
  change 242 * _ ≤ (484*28802)*L*R.G.Q e
  linarith only [h₂,h₃]

theorem rep_passages (s : R.Stopped) (s' : S.Stopped) (h : R.passing e) (g : S.passing f) :
    R.repetition S e f ≤ (484*28802)*((1+R.G.θ e)*(1+S.G.θ f)) := by
  rcases le_total (S.G.Q f) (R.G.Q e) with hq|hq
  · exact R.rep_highQ S s s' h g hq
  rw [R.symmetric_cost,mul_comm (1+R.G.θ e)]
  exact S.rep_highQ R s' s g h hq

abbrev firstD (e : Edge A.n) (t : ℝ) := |t-R.G.τ e| * (R.G.path e).D t
lemma int_firstD (e : Edge A.n) (hs : J ⊆ R.P.J) : IntegrableOn (R.firstD e) J volume :=
  (((continuousOn_id.sub (continuousOn_const (c:=R.G.τ e))).abs.mul
    (R.G.path e).cD).integrableOn_Icc).mono_set hs

abbrev logPlus (e : Edge A.n) := max 0 (Real.log (R.G.θ e))

lemma firstD_bound (s : R.Stopped) (h : R.passing e) (hs : J ⊆ R.P.J) :
    (∫ t in J, R.firstD e t) ≤ 3456002*(1+R.logPlus e) := by
  have hh := (R.arc s h).pmoment
  rw [R.arc_theta,intervalIntegral.integral_of_le (R.arc s h).orbit.time,← integral_Icc_eq_integral_Ioc] at hh
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)))
  exact setIntegral_mono_set (R.int_firstD e Subset.rfl)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall
      (fun x hx => mul_nonneg (abs_nonneg _) ((R.G.path e).D_nn hx)))) hs.eventuallySubset

lemma kernel_D (e f : Edge A.n) (ht : t ∈ R.commonSet S) :
    R.kernel S e f t ≤ 4*((R.G.path e).D t + (S.G.path f).D t) := by
  have h := Repeat.young R.nn (by norm_num : (0:ℝ) ≤ 2)
    ((R.regular e).pos t (R.common_left S ht)) ((S.regular f).pos t (R.common_right S ht))
    zero_lt_one le_rfl
  simp only [one_pow,inv_one,one_mul,mul_inv,show (2:ℝ)*2 = 4 by norm_num] at h
  exact h

end
end NewtonI.Physical.Trial
