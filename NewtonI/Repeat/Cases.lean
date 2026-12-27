import NewtonI.Repeat.Inputs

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

abbrev moment (e f : Edge A.n) := Repeat.moment 2 R.N (R.commonTime S) (R.rad e) (S.rad f)
abbrev repetition (e f : Edge A.n) := Repeat.cost 2 R.N (R.commonTime S) (R.rad e) (S.rad f)

lemma symmetric_cost (e f : Edge A.n) : R.repetition S e f = S.repetition R f e := by
  unfold repetition commonTime
  rw [min_comm]
  exact Repeat.symm

lemma moment_le (e f : Edge A.n) (z : ℝ) : R.repetition S e f ≤ R.moment S e f z :=
  Repeat.cost_le R.nn (by norm_num) (R.regular_sub e (min_le_left _ _))
    (S.regular_sub f (min_le_right _ _)) z

lemma small_pair (s : R.Stopped) (s' : S.Stopped) (a : R.repeatSize) (a' : S.repeatSize)
    (h : R.passing e) (g : S.passing f)
    (ht : min (R.G.θ e) (S.G.θ f) ≤ R.N^(-R.L.chi)) :
    R.repetition S e f ≤ R.repeatLimit := by
  have he := Repeat.both R.nn (show (0:ℝ) ≤ 2 by norm_num) (R.common_zero S)
    (R.regular_sub e (min_le_left _ _)) (S.regular_sub f (min_le_right _ _))
    (show (0:ℝ) < 1/121 by norm_num) (show 1 ≤ A.b^2 from one_le_pow₀ A.b1)
    (R.peak s a h (min_le_left _ _)) (S.peak s' a' g (min_le_right _ _))
  refine le_trans he (le_trans ?_ (R.rep_both a))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (min (R.G.θ e) (S.G.θ f))^(1/4:ℝ) ≤ R.ζ
  apply (Real.rpow_le_rpow (le_min (R.G.θ_pos e).le (S.G.θ_pos f).le) ht
    (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq
  rw [← Real.rpow_mul R.nn.le,ζ,Repeat.z]
  congr 1
  ring

lemma one_pair (s : R.Stopped) (s' : S.Stopped) (a : R.repeatSize) (a' : S.repeatSize)
    (hl : R.L = S.L) (h : R.passing e) (g : ¬ S.G.isolated S.L f) :
    R.repetition S e f ≤ R.repeatLimit := by
  have hg := S.diffuse s' a'.1 g (min_le_right R.P.s S.P.s)
  unfold ζ at hg
  rw [← hl] at hg
  exact (Repeat.single R.nn (by norm_num : (0:ℝ) ≤ 2) (R.common_zero S)
    (R.regular_sub e (min_le_left _ _)) (S.regular_sub f (min_le_right _ _))
    (by norm_num : (0:ℝ) < 1/121) (one_le_pow₀ A.b1) R.ζ_pos R.ζ_le
    (R.peak s a h (min_le_left _ _)) hg).trans (R.rep_single a)

lemma no_pair (s : R.Stopped) (s' : S.Stopped) (a : R.repeatSize) (a' : S.repeatSize)
    (hl : R.L = S.L) (h : ¬ R.G.isolated R.L e) (g : ¬ S.G.isolated S.L f) :
    R.repetition S e f ≤ R.repeatLimit := by
  have hg := S.diffuse s' a'.1 g (min_le_right R.P.s S.P.s)
  unfold ζ at hg
  rw [← hl] at hg
  exact (Repeat.neither R.nn (by norm_num : (0:ℝ) ≤ 2) (R.common_zero S)
    (R.regular_sub e (min_le_left _ _)) (S.regular_sub f (min_le_right _ _)) (R.common_short S)
    R.βr_pos a.1.order R.ζ_le (R.diffuse s a.1 h (min_le_left _ _)) hg).trans (R.rep_none a)

def exceptional (e f : Edge A.n) :=
  R.passing e ∧ S.passing f ∧ R.N^(-R.L.chi) ≤ R.G.θ e ∧ S.N^(-S.L.chi) ≤ S.G.θ f

theorem lemma_repeat (s : R.Stopped) (s' : S.Stopped) (a : R.repeatSize) (a' : S.repeatSize)
    (hl : R.L = S.L) (hb : ¬ R.P.tiny e) (hg : ¬ S.P.tiny f) :
    R.repetition S e f ≤ R.repeatLimit ∨ R.exceptional S e f := by
  by_cases hi : R.G.isolated R.L e
  · have h : R.passing e := ⟨hi,hb⟩
    by_cases hj : S.G.isolated S.L f
    · have g : S.passing f := ⟨hj,hg⟩
      rcases le_total (min (R.G.θ e) (S.G.θ f)) (R.N^(-R.L.chi)) with ha|ha
      · exact .inl (R.small_pair S s s' a a' h g ha)
      · exact .inr ⟨h,g,(le_min_iff.mp ha).1,by rw [← hl]; exact (le_min_iff.mp ha).2⟩
    · exact .inl (R.one_pair S s s' a a' hl h hj)
  by_cases hj : S.G.isolated S.L f
  · left
    rw [R.symmetric_cost]
    have he := S.one_pair R s' s a' a hl.symm ⟨hj,hg⟩ hi
    unfold repeatLimit at he
    rw [← hl] at he
    exact he
  exact .inl (R.no_pair S s s' a a' hl hi hj)

theorem exceptions_matching (s : R.Stopped) :
    IsMatching Edge.Adj {e | R.exceptional S e e} := by
  intro e he f hf ha
  exact (R.proposition_local s).angle e ⟨he.1.1,he.2.2.1⟩ f ⟨hf.1.1,hf.2.2.1⟩
    (R.adj.mpr ha)

end
end NewtonI.Physical.Trial
