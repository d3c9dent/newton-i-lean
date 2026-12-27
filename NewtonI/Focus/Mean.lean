import NewtonI.Focus.Physical

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Focus
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R S : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {k c d Z : ℝ} {l : PairId A.n}

abbrev pairPlus (l : PairId A.n) := R.plus (R.label l) * S.plus (S.label l)
lemma pairPlus_one (l : PairId A.n) : 1 ≤ R.pairPlus S l :=
  one_le_mul_of_one_le_of_one_le (R.plus_one _) (S.plus_one _)

lemma mean_formula (l : PairId A.n) :
    R.meanCost S l =
      (∫ t in R.commonSet S, (R.wordCenters S).near l t * R.bare S l t) +
        R.m₀ S l / (R.wordCenters S).U l := by
  have hi : IntegrableOn (fun t => (R.wordCenters S).near l t * R.bare S l t)
      (R.commonSet S) volume :=
    ((((continuousOn_id.sub continuousOn_const).abs).inf
      ((continuousOn_id.sub continuousOn_const).abs)).mul (R.bare_cont S l)).integrableOn_Icc
  have hj : IntegrableOn (fun t => |t-R.τ₀ S l| * R.bare S l t)
      (R.commonSet S) volume :=
    ((continuousOn_id.sub continuousOn_const).abs.mul (R.bare_cont S l)).integrableOn_Icc
  unfold meanCost
  rw [← R.chosen_center S l,← integral_div,← integral_add hi (hj.div_const _)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  change (_ + |t-R.τ₀ S l| / _) * _ = _ + _
  ring

lemma mean_regular (hr : l ∈ R.regularSet S) : R.meanCost S l = 2*R.m₀ S l := by
  rw [R.mean_formula S l]
  simp only [Words.Centers.near,wordCenters,ite_eq_left hr,min_self,div_one]
  rw [R.chosen_center,two_mul]

lemma log_le_plus (h : R.passing e) : R.logPlus e ≤ Real.log (R.plus e) := by
  refine _root_.max_le (Real.log_nonneg (R.plus_one e)) (Real.log_le_log (R.G.θ_pos e) ?_)
  rw [plus,ite_eq_left h]
  linarith

lemma mean_exceptional (s : R.Stopped) (v : S.Stopped) (hr : l ∉ R.regularSet S)
    (h : R.exceptional S (R.label l) (S.label l)) :
    R.meanCost S l ≤ 27648017*(1+Real.log (R.pairPlus S l)) ∧
    (R.wordCenters S).U l ≤ 13940169*R.pairPlus S l := by
  obtain ⟨hu,hw⟩ := R.two_mixed S s v h.1 h.2.1 measurableSet_Icc (Set.Subset.refl _)
  have hi := R.pairPlus_one S l
  have hj := Real.log_nonneg hi
  have hx := R.log_le_plus h.1
  have hy := S.log_le_plus h.2.1
  have he : Real.log (R.pairPlus S l) = Real.log (R.plus (R.label l)) +
      Real.log (S.plus (S.label l)) := Real.log_mul
    (zero_lt_one.trans_le (R.plus_one _)).ne' (zero_lt_one.trans_le (S.plus_one _)).ne'
  have hn := R.m₀_nn S l
  have hd : R.m₀ S l / (1+R.m₀ S l) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [R.mean_formula S l]
  simp only [Words.Centers.near,wordCenters,ite_eq_right hr]
  refine ⟨(add_le_add hw hd).trans (by linarith only [hx,hy,he,hj]),?_⟩
  have hz : R.m₀ S l ≤ 13940168*R.pairPlus S l := by
    unfold pairPlus
    rw [plus,plus,ite_eq_left h.1,ite_eq_left h.2.1]
    exact hu
  linarith only [hi,hz]

end
end NewtonI.Physical.Trial
