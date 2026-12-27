import NewtonI.Diagonal.Cross
import NewtonI.Focus.Crude
import NewtonI.Words.Summation
import CoulombR3.Section3.DiagonalPhysical

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
open NewtonI.Words
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k Cdagger d : ℝ} {l : PairId A.n}

/-- Elapsed-time centres obtained by pulling the physical two-centre data
through each slot. The scale `U` is unchanged. -/
def pullCenters (u : PairId A.n → Slot (R.commonTime S)) :
    Centers (PairId A.n) where
  τ e := (u e).inverse (R.τ₀ S e)
  a e := (u e).inverse ((R.wordCenters S).a e)
  b e := (u e).inverse ((R.wordCenters S).b e)
  U := (R.wordCenters S).U
  one := (R.wordCenters S).one

lemma pull_clock_inverse {s : ℝ} (u : Slot s) (z : ℝ) : u.clock (u.inverse z) = z := by
  unfold Slot.clock Slot.inverse
  split <;> ring

lemma pull_d (u : PairId A.n → Slot (R.commonTime S)) (e : PairId A.n) (t : ℝ) :
    (R.pullCenters S u).d e t = (R.wordCenters S).d e ((u e).clock t) := by
  have iso := (u e).law.2
  have ha : |(u e).clock t - (R.wordCenters S).a e| =
      |t - (u e).inverse ((R.wordCenters S).a e)| := by
    have := iso t ((u e).inverse ((R.wordCenters S).a e))
    rwa [pull_clock_inverse] at this
  have hb : |(u e).clock t - (R.wordCenters S).b e| =
      |t - (u e).inverse ((R.wordCenters S).b e)| := by
    have := iso t ((u e).inverse ((R.wordCenters S).b e))
    rwa [pull_clock_inverse] at this
  have hτ : |(u e).clock t - (R.wordCenters S).τ e| =
      |t - (u e).inverse ((R.wordCenters S).τ e)| := by
    have := iso t ((u e).inverse ((R.wordCenters S).τ e))
    rwa [pull_clock_inverse] at this
  change
      min |t - (u e).inverse ((R.wordCenters S).a e)|
          |t - (u e).inverse ((R.wordCenters S).b e)| +
        |t - (u e).inverse ((R.wordCenters S).τ e)| / (R.wordCenters S).U e =
      min |(u e).clock t - (R.wordCenters S).a e|
          |(u e).clock t - (R.wordCenters S).b e| +
        |(u e).clock t - (R.wordCenters S).τ e| / (R.wordCenters S).U e
  rw [← ha, ← hb, ← hτ]

lemma pull_moment (u : PairId A.n → Slot (R.commonTime S))
    (hk : ∀ e, Measurable (R.diagKernel S k e)) (e : PairId A.n) (Sτ : ℝ) :
    Words.moment (fun f => (u f).pull (R.diagKernel S k f)) (R.pullCenters S u) Sτ e ≤
      Words.moment (R.diagKernel S k) (R.wordCenters S) (R.commonTime S) e := by
  let φ := (u e).clock
  have mp := (u e).law.1
  have mk : Measurable (R.diagKernel S k e) := hk e
  have md : Measurable fun t => ENNReal.ofReal ((R.wordCenters S).d e t) :=
    ENNReal.continuous_ofReal.measurable.comp ((R.wordCenters S).cd e).measurable
  have hF : Measurable fun t =>
      ENNReal.ofReal ((R.wordCenters S).d e t) * R.diagKernel S k e t := md.mul mk
  unfold Words.moment
  have hleft :
      (∫⁻ t in Icc 0 Sτ,
          ENNReal.ofReal ((R.pullCenters S u).d e t) *
            (u e).pull (R.diagKernel S k e) t) =
        ∫⁻ t in Icc 0 Sτ,
          ((u e).times.indicator fun t =>
            ENNReal.ofReal ((R.wordCenters S).d e (φ t)) *
              R.diagKernel S k e (φ t)) t := by
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    by_cases ht : t ∈ (u e).times
    · simp [Slot.pull, ht, R.pull_d S u e t, φ]
    · simp [Slot.pull, ht]
  rw [hleft]
  have h1 :
      (∫⁻ t in Icc 0 Sτ,
          ((u e).times.indicator fun t =>
            ENNReal.ofReal ((R.wordCenters S).d e (φ t)) *
              R.diagKernel S k e (φ t)) t) ≤
        ∫⁻ t, ((u e).times.indicator fun t =>
            ENNReal.ofReal ((R.wordCenters S).d e (φ t)) *
              R.diagKernel S k e (φ t)) t :=
    setLIntegral_le_lintegral _ _
  refine h1.trans ?_
  have h2 := mp.lintegral_comp hF
  have h3 :
      (∫⁻ t, ((u e).times.indicator fun t =>
          ENNReal.ofReal ((R.wordCenters S).d e (φ t)) *
            R.diagKernel S k e (φ t)) t) ≤
        ∫⁻ t, ENNReal.ofReal ((R.wordCenters S).d e t) * R.diagKernel S k e t := by
    refine (lintegral_mono fun t => ?_).trans_eq h2
    by_cases ht : t ∈ (u e).times
    · simp [ht, φ]
    · simp [ht]
  refine h3.trans ?_
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono fun t => ?_
  by_cases ht : t ∈ Icc 0 (R.commonTime S)
  · simp [ht]
  · have hz : R.diagKernel S k e t = 0 := by
      unfold diagKernel
      split
      · rfl
      · simp [word, piecewise_eq_of_notMem _ _ _ ht]
    simp [ht, hz]

lemma moment_finite (hk : 0 ≤ k) (e : PairId A.n) :
    Words.moment (R.diagKernel S k) (R.wordCenters S) (R.commonTime S) e ≠ ⊤ := by
  by_cases hd : e.IsDiag
  · simp [Words.moment, diagKernel, hd]
  · have : R.diagKernel S k e = R.word S k e := by
      funext t
      simp [diagKernel, hd]
    have hm : Words.moment (R.diagKernel S k) (R.wordCenters S) (R.commonTime S) e =
        Words.moment (R.word S k) (R.wordCenters S) (R.commonTime S) e := by
      simp [Words.moment, this]
    rw [hm, R.moment_real S hk]
    exact ENNReal.ofReal_ne_top

lemma surcharge_pull (u : PairId A.n → Slot (R.commonTime S))
    (hk : 0 ≤ k) (e : PairId A.n) (Sτ : ℝ) :
    Words.surcharge (fun f => (u f).pull (R.diagKernel S k f)) (R.pullCenters S u) Sτ
      1 ∅ e ≤
    Words.surcharge (R.diagKernel S k) (R.wordCenters S) (R.commonTime S) 1 ∅ e := by
  unfold Words.surcharge
  have hm := R.pull_moment S u (R.diagKernel_meas S k) e Sτ
  have hfin := R.moment_finite S hk e
  have hto : (Words.moment (fun f => (u f).pull (R.diagKernel S k f))
      (R.pullCenters S u) Sτ e).toReal ≤
      (Words.moment (R.diagKernel S k) (R.wordCenters S) (R.commonTime S) e).toReal :=
    ENNReal.toReal_mono hfin hm
  have hexp :
      ENNReal.ofReal (Real.exp (4 * (Words.moment (fun f => (u f).pull (R.diagKernel S k f))
        (R.pullCenters S u) Sτ e).toReal)) ≤
      ENNReal.ofReal (Real.exp (4 * (Words.moment (R.diagKernel S k)
        (R.wordCenters S) (R.commonTime S) e).toReal)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  simp only [Set.mem_empty_iff_false, ite_false, one_mul, pullCenters]
  exact mul_le_mul' hexp le_rfl

lemma surcharge_regular (hk : 0 ≤ k) (hd : ¬ l.IsDiag)
    (hr : l ∈ R.regularSet S) :
    Words.surcharge (R.diagKernel S k) (R.wordCenters S) (R.commonTime S) 1 ∅ l ≤
      ENNReal.ofReal (Real.exp (8 * k)) := by
  have hword : R.diagKernel S k l = R.word S k l := by
    funext t; simp [diagKernel, hd]
  have hm : Words.moment (R.diagKernel S k) (R.wordCenters S) (R.commonTime S) l =
      ENNReal.ofReal (k * R.meanCost S l) := by
    have hm' : Words.moment (R.diagKernel S k) (R.wordCenters S) (R.commonTime S) l =
        Words.moment (R.word S k) (R.wordCenters S) (R.commonTime S) l := by
      simp [Words.moment, hword]
    rw [hm', R.moment_real S hk]
  have hmean : R.meanCost S l = 2 * R.m₀ S l := R.mean_regular S hr
  have hmle : k * R.meanCost S l ≤ 2 * k := by
    rw [hmean]
    have : R.m₀ S l ≤ 1 := hr.1.trans R.repeatLimit_le_one
    nlinarith
  have hU : (R.wordCenters S).U l = 1 := by
    simp [wordCenters, hr]
  unfold Words.surcharge
  simp only [Set.mem_empty_iff_false, ite_false, one_mul, hm, hU]
  rw [ENNReal.toReal_ofReal (mul_nonneg hk (R.mean_nn S l))]
  have : Real.exp (4 * (k * R.meanCost S l)) * (1 : ℝ) ^ 2 ≤ Real.exp (8 * k) := by
    have := Real.exp_le_exp.mpr (show 4 * (k * R.meanCost S l) ≤ 8 * k by linarith)
    simpa using this
  simpa using ENNReal.ofReal_le_ofReal this

lemma pairPlus_power (w : R.WordData S k Cdagger d) (l : PairId A.n) :
    (R.pairPlus S l) ^ Focus.power k ≤ ((2 : ℝ) ^ Focus.power k) ^ 2 * A.b := by
  have hp : 0 ≤ Focus.power k := by linarith [Focus.power_ge w.step]
  have hu := zero_le_one.trans (R.plus_one (R.label l))
  have hv := zero_le_one.trans (S.plus_one (S.label l))
  have hh := mul_le_mul (R.plus_cost w.left hp w.scale₁ (R.label l))
    (S.plus_cost w.right hp w.scale₂ (S.label l)) (Real.rpow_nonneg hv _) (by positivity)
  rw [← Real.mul_rpow hu hv, mul_mul_mul_comm, ← sq, ← sq, Real.sq_sqrt A.bp.le] at hh
  simpa [pairPlus] using hh

lemma diag_eq_word (hd : ¬ l.IsDiag) : R.diagKernel S k l = R.word S k l := by
  funext t
  simp [diagKernel, hd]

lemma surcharge_nontiny
    (w : R.WordData S k Cdagger d) (hd : ¬ l.IsDiag)
    (hb : R.nonTiny l) (hb' : S.nonTiny l) :
    Words.surcharge (R.diagKernel S k) (R.wordCenters S) (R.commonTime S)
      (ENNReal.ofReal R.liftZ) (R.regularSet S) l ≤
      ENNReal.ofReal (Focus.base k * (((2 : ℝ) ^ Focus.power k) ^ 2 * A.b)) := by
  have hword := R.diag_eq_word S (k := k) hd
  have hs := R.surcharge S w.left w.right w.rl w.rr w.same hb hb' w.step (l := l)
  have hpow := R.pairPlus_power S w l
  have hbase : 0 ≤ Focus.base k := (Focus.base_pos k).le
  have hker :
      Words.surcharge (R.diagKernel S k) (R.wordCenters S) (R.commonTime S)
        (ENNReal.ofReal R.liftZ) (R.regularSet S) l =
      Words.surcharge (R.word S k) (R.wordCenters S) (R.commonTime S)
        (ENNReal.ofReal R.liftZ) (R.regularSet S) l := by
    simp [Words.surcharge, Words.moment, hword]
  rw [hker]
  refine hs.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left hpow hbase

lemma plus_center_cost (w : R.WordData S k Cdagger d) :
    (R.plus (R.label l)) ^ Focus.power k ≤ (2 : ℝ) ^ Focus.power k * Real.sqrt A.b ∧
      (S.plus (S.label l)) ^ Focus.power k ≤ (2 : ℝ) ^ Focus.power k * Real.sqrt A.b := by
  have hp : 0 ≤ Focus.power k := by linarith [Focus.power_ge w.step]
  exact ⟨R.plus_cost w.left hp w.scale₁ (R.label l),
    S.plus_cost w.right hp w.scale₂ (S.label l)⟩

lemma surcharge_one_eq_word (hd : ¬ l.IsDiag) :
    Words.surcharge (R.diagKernel S k) (R.wordCenters S) (R.commonTime S) 1 ∅ l =
      Words.surcharge (R.word S k) (R.wordCenters S) (R.commonTime S) 1 ∅ l := by
  simp [Words.surcharge, Words.moment, R.diag_eq_word S (k := k) hd]

lemma surcharge_one_nontiny
    (w : R.WordData S k Cdagger d) (hd : ¬ l.IsDiag)
    (hb : R.nonTiny l) (hb' : S.nonTiny l) :
    Words.surcharge (R.diagKernel S k) (R.wordCenters S) (R.commonTime S) 1 ∅ l ≤
      ENNReal.ofReal (Focus.base k * (R.pairPlus S l) ^ Focus.power k) := by
  have hk : 0 ≤ k := w.step
  by_cases hr : l ∈ R.regularSet S
  · have hreg := R.surcharge_regular S hk hd hr
    have hbase : Real.exp (8 * k) ≤ Focus.base k * (R.pairPlus S l) ^ Focus.power k := by
      have hplus : 1 ≤ R.pairPlus S l := R.pairPlus_one S l
      have hpow : 1 ≤ (R.pairPlus S l) ^ Focus.power k :=
        Real.one_le_rpow hplus (by linarith [Focus.power_ge hk])
      have hbse : Real.exp (8 * k) ≤ Focus.base k := by
        unfold Focus.base Focus.logCost
        have : 8 * k ≤ 4 * (k * 27648017) := by nlinarith
        have hexp := Real.exp_le_exp.mpr this
        have hsq : (1 : ℝ) ≤ 13940169 ^ 2 := by norm_num
        exact hexp.trans (le_mul_of_one_le_right (Real.exp_pos _).le hsq)
      exact hbse.trans (le_mul_of_one_le_right (Focus.base_pos k).le hpow)
    exact hreg.trans (ENNReal.ofReal_le_ofReal hbase)
  · rw [R.surcharge_one_eq_word S hd]
    have hs := R.surcharge S w.left w.right w.rl w.rr w.same hb hb' w.step (l := l)
    have heq :
        Words.surcharge (R.word S k) (R.wordCenters S) (R.commonTime S) 1 ∅ l =
          Words.surcharge (R.word S k) (R.wordCenters S) (R.commonTime S)
            (ENNReal.ofReal R.liftZ) (R.regularSet S) l := by
      simp [Words.surcharge, hr]
    rwa [heq]

lemma surcharge_one_fee
    (w : R.WordData S k Cdagger d) (hd : ¬ l.IsDiag)
    (hb : R.nonTiny l) (hb' : S.nonTiny l) :
    Words.surcharge (R.diagKernel S k) (R.wordCenters S) (R.commonTime S) 1 ∅ l ≤
      ENNReal.ofReal (Focus.base k * (((2 : ℝ) ^ Focus.power k) ^ 2 * A.b)) := by
  refine (R.surcharge_one_nontiny S w hd hb hb').trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (R.pairPlus_power S w l) (Focus.base_pos k).le

lemma pull_mass (u : PairId A.n → Slot (R.commonTime S)) (e : PairId A.n) (Sτ : ℝ) :
    (∫⁻ t in Icc 0 Sτ, (u e).pull (R.diagKernel S k e) t) ≤
      ∫⁻ t in Icc 0 (R.commonTime S), R.diagKernel S k e t :=
  ((u e).bound (R.diagKernel S k e) (R.diagKernel_meas S k e) 0 Sτ).2.1

lemma pull_finite (u : PairId A.n → Slot (R.commonTime S)) (hk : 0 ≤ k)
    (e : PairId A.n) (Sτ : ℝ) :
    Words.moment (fun f => (u f).pull (R.diagKernel S k f)) (R.pullCenters S u) Sτ e ≠ ⊤ :=
  ne_of_lt ((R.pull_moment S u (R.diagKernel_meas S k) e Sτ).trans_lt
    (lt_of_le_of_ne le_top (R.moment_finite S hk e)))

end
end NewtonI.Physical.Trial
