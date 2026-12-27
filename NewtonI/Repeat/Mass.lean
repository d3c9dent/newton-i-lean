import NewtonI.Mixed.Width
import CoulombR3.Section2.RepeatScales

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

variable {E : Set ℝ}

lemma mass_measure (e : Edge A.n) (hm : MeasurableSet E) (hj : J ⊆ R.P.J) (he : J ⊆ E) :
    Repeat.mass R.N (R.rad e) J ≤ (R.G.path e).dStar.μ.real E := by
  let P := R.G.path e
  have h : E ∩ Ioc 0 P.s =ᵐ[volume] E ∩ P.J := by
    filter_upwards [Ioc_ae_eq_Icc (μ:=volume) (a:=0) (b:=P.s)] with x hx
    exact and_congr_right fun _ => hx
  rw [R.mass_eq,P.dStar.apply hm P.dd,setIntegral_congr_set h]
  apply le_add_of_nonneg_of_le (mul_nonneg (div_nonneg P.dStar.nn P.dd.le) measureReal_nonneg)
  exact setIntegral_mono_set (P.interval inter_subset_right P.cD)
    ((ae_restrict_iff' (hm.inter measurableSet_Icc)).mpr
      (Eventually.of_forall fun _ ht => P.D_nn ht.2)) (subset_inter he hj).eventuallySubset

lemma mass_scaled (e : Edge A.n) (hm : MeasurableSet E) (hj : J ⊆ R.P.J) (he : J ⊆ E) :
    Repeat.mass R.N (R.rad e) J ≤ 1*Real.log R.N*(R.G.μ e).real E := by
  have h := (R.G.extra e).dStar_bound hm zero_le_one (fun x hx =>
    (R.G.path e).scale_upper (max x 0) ⟨le_max_right _ _,max_le hx.2.2 R.P.origin⟩)
  rw [mul_one] at h
  rw [one_mul]
  exact ((R.mass_measure e hm hj he).trans h).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (log_pos_of_three_le R.P.sample).le
      R.P.a.one) measureReal_nonneg)

abbrev repScales := Repeat.Scales R.L 1 1 R.N
abbrev ζ := Repeat.z R.L R.N
abbrev βr := Repeat.b R.N

lemma rep_impulse (s : R.Stopped) (hi : ¬R.G.isolated R.L e) (hu : u ≤ R.P.s) :
    Repeat.impulse R.N u (R.rad e) ≤ R.ζ^2*R.N^(-(1/3:ℝ)) := by
  apply (Repeat.impulse_restrict R.nn (R.regular e) hu).trans
  rw [R.impulse_eq]
  have he := R.light_impulse s (le_of_not_ge fun hw => hi ((R.proposition_local s).large e hw))
  apply he.trans
  rw [ζ,Repeat.z,← Real.rpow_mul_natCast R.nn.le,← Real.rpow_add R.nn]
  apply Real.rpow_le_rpow_of_exponent_le R.one
  have ha := R.L.hlam_lt
  norm_num at ha
  push_cast
  linarith [R.L.hnu_lt,Edges.chi_rel R.L]

lemma βr_pos : 0 < R.βr := Real.rpow_pos_of_pos R.nn _
lemma ζ_pos : 0 < R.ζ := Real.rpow_pos_of_pos R.nn _
lemma ζ_le : R.ζ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos R.one
  (show -R.L.chi/4 ≤ 0 by linarith [R.L.chi_pos])

lemma weak_mass (a : R.repScales) (h : R.G.star e ≤ R.N^(-R.L.a/2)) (hj : J ⊆ R.P.J) :
    Repeat.mass R.N (R.rad e) J ≤ R.ζ :=
  (R.mass_measure e MeasurableSet.univ hj (subset_univ J)).trans (h.trans a.weak)

lemma recent_mass (a : R.repScales) (h : R.G.recent R.L e) (hj : J ⊆ R.P.J) :
    Repeat.mass R.N (R.rad e) J ≤ R.βr⁻¹ := by
  have hp := log_pos_of_three_le R.P.sample
  exact (R.mass_scaled e MeasurableSet.univ hj (subset_univ J)).trans
    ((mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ 1*Real.log R.N)).trans a.total)

lemma recent_window (a : R.repScales) (h : R.G.recent R.L e) (hu : u ≤ R.P.s) :
    ∃ τ d : ℝ, 0 ≤ d ∧ d ≤ R.βr^2 ∧ (∀ t ∈ Icc 0 u, |t-τ| ≤ 2) ∧
      Repeat.mass R.N (R.rad e) (Icc 0 u \ {t | |t-τ| ≤ d}) ≤ R.βr^5 := by
  obtain ⟨z,hz,he⟩ := R.G.tail_attained e
  have ha : z ≤ 1 := hz.2.trans A.D.B.hT_le_one
  refine ⟨max z 0,R.G.Δ,Real.rpow_nonneg R.nn.le _,a.width,?_,?_⟩
  · intro t ht
    have ht' := ht.2.trans (hu.trans (R.P.duration.trans A.D.B.hT_le_one))
    rw [abs_le]
    constructor <;> linarith [max_le ha zero_le_one,le_max_right z 0,ht.1]
  · let E := {t | R.G.Δ < |t-z|}
    have hm : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
    apply le_trans _ a.tail
    apply le_trans (R.mass_scaled e hm (sdiff_subset.trans (Icc_subset_Icc_right hu)) ?_)
    · have hp := log_pos_of_three_le R.P.sample
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht : (R.G.μ e).real E ≤ R.N^(-(1/1000:ℝ)) := he.ge.trans h.2
      exact ht.trans (by linarith [Real.rpow_pos_of_pos R.nn (-(1/1000:ℝ))])
    · intro x hx
      have ht : R.G.Δ < |x-max z 0| := lt_of_not_ge hx.2
      change R.G.Δ < |x-z|
      refine ht.trans_le ?_
      rcases le_total 0 z with h₀|h₀
      · rw [max_eq_left h₀]
      · rw [max_eq_right h₀,sub_zero,abs_of_nonneg hx.1.1,abs_of_nonneg (by linarith [hx.1.1])]
        linarith

end
end NewtonI.Physical.Trial
