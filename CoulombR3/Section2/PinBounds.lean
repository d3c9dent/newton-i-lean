import CoulombR3.Section2.PinDensity

open MeasureTheory Set Filter
open scoped ENNReal
namespace CoulombR3.Section2.FreePin
open CoulombR3.Section1

theorem support {N c R a T A : ℝ} (hn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R)
    (ht : 0 < T) (ha : 0 < a) (hs : c/N ≤ 1) (s : ℝ) :
    law N c R a T A s (box a T R)ᶜ = 0 := by
  have hb : MeasurableSet (box a T R) := measurableSet_Icc.prod
    (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet)
  have hz : ref a T R (spatial (c/N) (B R)) (box a T R)ᶜ = 0 := by
    rw [ref_eq,withDensity_apply _ hb.compl,Measure.restrict_restrict hb.compl]
    simp
  rw [law,sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hp := pos_dom hn hc hr ht hs (blockTrunc_measurableSet T N s (i+1))
    (trunc_sub hn ht ha s hi) (box a T R)ᶜ
  have hg := neg_dom hn hc hr ht ha (box a T R)ᶜ
  rw [smul_apply,smul_eq_mul,hz,mul_zero] at hp hg
  rw [block,smul_apply,smul_eq_mul,add_apply,nonpos_iff_eq_zero.mp hp]
  split <;> simp [nonpos_iff_eq_zero.mp hg]

/-- A single C₆ works simultaneously for support, mass and logarithmic exponent.
The position law is unchanged by arbitrary further restrictions. -/
theorem bounds {c R a T A : ℝ} (hc : 0 < c) (hr : 1 ≤ R)
    (ht : 0 < T) (ha : 0 < a) (hA : 0 < A) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ R ≤ C₆ ∧ B R ≤ C₆ ∧ ∀ᶠ N : ℝ in atTop,
      ∀ s : ℝ, ∃ m : Measure R3, IsProbabilityMeasure m ∧ ∀ U : Set RoughPin,
        let ν := (law N c R a T A s).restrict U
        ν (box a T R)ᶜ = 0 ∧ ν univ ≤ ENNReal.ofReal C₆ ∧
        ν ≤ ENNReal.ofReal (C₆ * Real.log N ^ C₆) • ref a T R m := by
  let D := max 3 (max (max R (B R)) (max (cost c R T / A) (Cden c R a T A)))
  have h3 : 3 ≤ D := le_max_left .. 
  have hB : max R (B R) ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hC : max (cost c R T / A) (Cden c R a T A) ≤ D :=
    (le_max_right ..).trans (le_max_right ..)
  refine ⟨D,by linarith,(le_max_left ..).trans hB,(le_max_right ..).trans hB,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),eventually_ge_atTop c] with N hn hnc s
  have hN : 0 < N := by linarith
  have hs := (div_le_one hN).mpr hnc
  obtain ⟨m,hm,hd⟩ := roughdensity hn hc hr ht ha hA hs s
  refine ⟨m,hm,?_⟩
  intro U ν
  refine ⟨nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq (support hn hc hr ht ha hs s)),
    (restricted_mass hn hc hr (hs.trans hr) ha ht hA s U).trans
      (ENNReal.ofReal_le_ofReal ((le_max_left ..).trans hC)),?_⟩
  apply Measure.restrict_le_self.trans
  apply hd.trans
  intro E
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul ((le_max_right ..).trans hC) _ (by have := log_pos_of_three_le hn; positivity) (by linarith)
  rw [← Real.rpow_natCast,show ((3:ℕ):ℝ) = 3 by norm_num]
  exact Real.rpow_le_rpow_of_exponent_le (one_lt_log_of_three_le hn).le h3
end CoulombR3.Section2.FreePin

