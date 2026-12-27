import NewtonI.Focus.Bills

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

/-- Focus data for two prefixes. The cutoff `Cdagger` is the aggregation
constant `C_† ≥ 2` of (eq:aggregate). It is independent of the rank
parameter `cRank` used for `n_* = ⌈cRank log N⌉`. -/
structure WordData (k Cdagger d : ℝ) : Prop where
  left : R.Stopped
  right : S.Stopped
  rl : R.repeatSize
  rr : S.repeatSize
  tl : R.traceSize
  tr : S.traceSize
  same : R.L = S.L
  cost : R.P.a.A₀ = S.P.a.A₀
  scale₁ : 2*(Focus.power k+1)*R.q.df ≤ R.q.D
  scale₂ : 2*(Focus.power k+1)*S.q.df ≤ S.q.D
  agg₁ : R.aggregate Cdagger d
  agg₂ : S.aggregate Cdagger d
  step : 0 ≤ k
  cutoff : 2 ≤ Cdagger

def unitFee (k c : ℝ) (l : PairId A.n) :=
  k*base k*(R.pairPlus S l)^Focus.power k / R.depthBill S c (Focus.power k+1) l

lemma unitFee_nn (hk : 0 ≤ k) (c : ℝ) (l : PairId A.n) : 0 ≤ R.unitFee S k c l := by
  have := base_pos k
  have := zero_lt_one.trans_le (R.pairPlus_one S l)
  unfold unitFee depthBill
  positivity

def normWord (k c : ℝ) (l : PairId A.n) := R.word S (R.unitFee S k c l) l

def blockBase (k c : ℝ) := k*base k*((1+c)^(Focus.power k+1))^2

lemma blockBase_nn (hk : 0 ≤ k) (c : ℝ) : 0 ≤ blockBase k c :=
  mul_nonneg (mul_nonneg hk (base_pos _).le) (sq_nonneg _)

variable {R S}
namespace WordData
variable (w : R.WordData S k c d)
include w

lemma normalize (h : R.nonTiny l) (g : S.nonTiny l) (ht : t ∈ R.commonSet S) :
    Words.charged (R.word S k) (R.wordCenters S) (R.commonTime S)
      (ENNReal.ofReal R.liftZ) (R.regularSet S) l t ≤
    ENNReal.ofReal (R.depthBill S c (Focus.power k+1) l)*R.normWord S k c l t := by
  have hk := w.step
  have hp := zero_lt_one.trans_le (R.pairPlus_one S l)
  have he := base_pos k
  have hb : 0 < R.depthBill S c (Focus.power k+1) l := Real.exp_pos _
  unfold Words.charged normWord
  rw [R.word_eval S k l ht,R.word_eval S _ l ht]
  refine (mul_le_mul' (R.surcharge S w.left w.right w.rl w.rr w.same h g hk) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hb.le,
    ← mul_assoc (R.depthBill S _ _ _),unitFee,mul_div_cancel₀ _ hb.ne']
  congr 1
  ring

lemma price (l : PairId A.n) :
    R.unitFee S k c l * R.secantScale S (R.label l) (S.label l) ≤ blockBase k c := by
  have hk := w.step
  have he := base_pos k
  have hb : 0 < R.depthBill S c (Focus.power k+1) l := Real.exp_pos _
  have hf := R.pair_scale S w.left w.right w.cutoff (by linarith [power_ge hk])
    w.scale₁ w.scale₂ l
  rw [unitFee,div_mul_eq_mul_div,div_le_iff₀ hb,blockBase,mul_assoc,mul_assoc (k*base k)]
  exact mul_le_mul_of_nonneg_left hf (mul_nonneg hk he.le)

end WordData

end
end NewtonI.Physical.Trial
