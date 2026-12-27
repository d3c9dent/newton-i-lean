import NewtonI.Focus.Block
import NewtonI.Mixed.Width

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

abbrev spread (l : PairId A.n) (t : ℝ) := 1+|t-R.eventT l| / R.eventH l
lemma spread_nn (l : PairId A.n) (t : ℝ) : 0 ≤ R.spread l t :=
  add_nonneg zero_le_one (div_nonneg (abs_nonneg _) (R.G.hh _).le)
lemma spread_cont (l : PairId A.n) : Continuous (R.spread l) :=
  continuous_const.add ((continuous_id.sub continuous_const).abs.div_const _)

lemma word_spread (hk : 0 ≤ k) (l : PairId A.n) :
    (∫⁻ t in R.commonSet S, R.word S k l t * ENNReal.ofReal (R.spread l t)) =
      ENNReal.ofReal (k * ∫ t in R.commonSet S, R.spread l t * R.bare S l t) := by
  have hi : IntegrableOn (fun t => R.spread l t * R.bare S l t) (R.commonSet S) volume :=
    ((R.spread_cont l).continuousOn.mul (R.bare_cont S l)).integrableOn_Icc
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hi.const_mul k)]
  · apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [R.word_eval S k l ht,← ENNReal.ofReal_mul (mul_nonneg hk (R.bare_nn S l t)),
      mul_assoc,mul_comm (R.bare S l t)]
  exact Eventually.of_forall fun _ => mul_nonneg hk (mul_nonneg (R.spread_nn _ _) (R.bare_nn S _ _))

lemma normWord_swap (k c : ℝ) (l : PairId A.n) : R.normWord S k c l = S.normWord R k c l := by
  have ha : R.unitFee S k c l = S.unitFee R k c l := by
    simp only [unitFee,pairPlus,depthBill]
    rw [mul_comm (R.plus _),add_comm (R.penalty _ _)]
  unfold normWord word bare commonSet commonTime
  rw [ha,R.swap_kernel,min_comm]

lemma mix_same (k : ℝ) : R.mixFactor k = S.mixFactor k := by
  unfold mixFactor K
  rw [R.sameC S]

lemma WordData.swap {R S : Trial A} (w : R.WordData S k c d) : S.WordData R k c d :=
  ⟨w.right,w.left,w.rr,w.rl,w.tr,w.tl,w.same.symm,w.cost.symm,w.scale₂,w.scale₁,
    w.agg₂,w.agg₁,w.step,w.cutoff⟩

lemma WordData.width {R S : Trial A} (w : R.WordData S k c d) (h : R.G.isolated R.L (R.label l)) :
    (∫⁻ t in R.commonSet S, R.normWord S k c l t * ENNReal.ofReal (R.spread l t)) ≤
      ENNReal.ofReal (R.mixFactor k * Real.sqrt (R.eventW l * S.eventW l)) := by
  have hp := R.unitFee_nn S w.step c l
  rw [normWord,R.word_spread S hp]
  apply ENNReal.ofReal_le_ofReal
  have hi := R.lemma_mixedpulse S w.left w.right w.tr h (S.label l) (Set.Subset.refl _)
  apply (mul_le_mul_of_nonneg_left hi hp).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w.crude l)
    (mul_nonneg (pow_nonneg A.bp.le _) (sq_nonneg _))) (Real.sqrt_nonneg _)

end
end NewtonI.Physical.Trial
