import NewtonI.Focus.Mean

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

abbrev liftZ := R.N^(R.L.chi/5)
lemma liftZ_one : 1 ≤ R.liftZ := Real.one_le_rpow R.one (by linarith [R.L.chi_pos])
lemma liftZ_mul : R.liftZ*R.repeatLimit = 1 := by
  rw [liftZ,repeatLimit,← Real.rpow_add R.nn,show R.L.chi/5 + -R.L.chi/5 = 0 by ring,
    Real.rpow_zero]

def nonTiny (l : PairId A.n) := ¬ R.P.tiny (R.label l)

lemma exception (s : R.Stopped) (v : S.Stopped) (a : R.repeatSize) (b : S.repeatSize)
    (he : R.L = S.L) (h : R.nonTiny l) (g : S.nonTiny l) (hr : l ∉ R.regularSet S) :
    R.exceptional S (R.label l) (S.label l) :=
  (R.lemma_repeat S s v a b he h g).resolve_left (fun hu => hr ⟨hu,h⟩)

theorem surcharge (s : R.Stopped) (v : S.Stopped) (a : R.repeatSize) (b : S.repeatSize)
    (he : R.L = S.L) (h : R.nonTiny l) (g : S.nonTiny l) (hk : 0 ≤ k) :
    Words.surcharge (R.word S k) (R.wordCenters S) (R.commonTime S)
      (ENNReal.ofReal R.liftZ) (R.regularSet S) l ≤
        ENNReal.ofReal (base k * (R.pairPlus S l)^Focus.power k) := by
  have hp := R.pairPlus_one S l
  have hl := Real.log_nonneg hp
  rw [Words.surcharge,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    R.moment_real S hk,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hk (R.mean_nn S l))]
  apply ENNReal.ofReal_le_ofReal
  apply exp_bound hp (zero_le_one.trans ((R.wordCenters S).one l))
  · by_cases hr : l ∈ R.regularSet S
    · rw [ite_eq_left hr,ENNReal.toReal_ofReal (zero_le_one.trans R.liftZ_one),R.mean_regular S hr]
      have hh := mul_le_mul_of_nonneg_left (show R.m₀ S l ≤ R.repeatLimit from hr.1)
        (zero_le_one.trans R.liftZ_one)
      rw [R.liftZ_mul] at hh
      calc
        _ = (2*k)*(R.liftZ * R.m₀ S l) := by ring
        _ ≤ 2*k := mul_le_of_le_one_right (by positivity) hh
        _ ≤ logCost k := by unfold logCost; linarith
        _ ≤ _ := le_mul_of_one_le_right (log_nn hk) (by linarith)
    · rw [ite_eq_right hr,ENNReal.toReal_one,one_mul,logCost,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (R.mean_exceptional S s v hr (R.exception S s v a b he h g hr)).1 hk
  by_cases hr : l ∈ R.regularSet S
  · simp only [wordCenters,ite_eq_left hr]
    linarith only [hp]
  exact (R.mean_exceptional S s v hr (R.exception S s v a b he h g hr)).2

end
end NewtonI.Physical.Trial
