import NewtonI.Fan.Polynomial

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Fan
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix Occupation Net
open scoped Classical
set_option maxRecDepth 3800
variable {A : Cover.Family} {B : NewtonExtended} {q : Settings} {n : ℕ} {t u p d U C D G L r b s : ℝ}

abbrev levels (u : ℝ) := ((⌊Real.logb 2 (1 / Real.sqrt u)⌋₊ : ℕ) : ℝ) + 2
lemma gpos : 0 < gamma0 := gamma0_pos
lemma bpos : 0 < beta0 := half_pos gpos
lemma gsmall : gamma0 < 1/100000 := by norm_num [gamma0]
lemma w_one (hn : 1 ≤ (n:ℝ)) : 1 ≤ width n := Real.one_le_rpow hn gpos.le

lemma band_powers (hn : 1 ≤ (n:ℝ)) :
    (n:ℝ)⁻¹ ≤ Real.sqrt (fanScale n) ∧
    Real.sqrt (fanScale n) ≤ (n:ℝ)^(-(1/8:ℝ)) ∧
    fanScale n*(n:ℝ)^(1/3:ℝ) ≤ (n:ℝ)^(-(1/8:ℝ)) ∧
    fanInner n ≤ Real.sqrt (fanScale n) := by
  have hp := zero_lt_one.trans_le hn
  rw [fanScale,fanInner,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_neg_one,← Real.rpow_add hp]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Real.rpow_le_rpow_of_exponent_le hn <;>
    linarith [gsmall,gpos]

lemma level_eventual : ∀ᶠ n : ℕ in atTop, levels (fanScale n) ≤ width n := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [Probe.log_le 1 ((Real.log 2)⁻¹+2) (by positivity) gpos,
    Bulk.grows 1,eventually_ge_atTop 1] with n hN hL hn
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb : 0 < fanScale n := Real.rpow_pos_of_pos (zero_lt_one.trans_le h₁) _
  have h₂ := Real.sqrt_pos.mpr hb
  have hu : 1 ≤ 1/Real.sqrt (fanScale n) :=
    (one_le_div h₂).mpr (Real.sqrt_le_one.mpr (fanScale_le_one h₁))
  have hd : 1/Real.sqrt (fanScale n) ≤ n := by
    rw [one_div]
    simpa using inv_anti₀ (inv_pos.mpr (zero_lt_one.trans_le h₁)) (band_powers h₁).1
  have hx := Real.log_le_log (zero_lt_one.trans_le hu) hd
  have he := Nat.floor_le (div_nonneg (Real.log_nonneg hu) hl.le)
  rw [levels,Real.logb]
  rw [pow_one] at hN
  unfold probeLog at hN hL
  unfold width
  simp only [div_eq_mul_inv] at he hx ⊢
  linarith only [he,hL,hN,mul_le_mul_of_nonneg_right hx (inv_pos.mpr hl).le]

lemma gain (hn : 1 ≤ (n:ℝ)) :
    width n ^ 25000 * (n:ℝ)^(-(1/8:ℝ)) ≤ (n:ℝ)^(-(1/50:ℝ)) := by
  have hp := zero_lt_one.trans_le hn
  rw [width,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hn
  norm_num [gamma0]

lemma path_gain (hn : 1 ≤ (n:ℝ)) (h : Fit B (width n))
    (hl : levels (fanScale n) ≤ width n) {k : ℕ} (hk : k ≤ 300) :
    shortPrice B (width n) * Real.sqrt (fanScale n) +
      longPrice B (width n) * levels (fanScale n)^k * (fanScale n*(n:ℝ)^(1/3:ℝ)) ≤
    2*((n:ℝ)^(-(1/50:ℝ)) + fanScale n * (n:ℝ)^(6/50:ℝ)) := by
  have hp := zero_lt_one.trans_le hn
  have he := h.elm (by unfold levels; positivity : 0 ≤ levels (fanScale n)) hl
  have hc := (h.long.mul (he.pow k)).raise (show 24100+1*k ≤ 25000 by omega)
  have hx := h.short.raise (show 12000 ≤ 25000 by decide)
  obtain ⟨_,hd,hf,_⟩ := band_powers hn
  have hh := (mul_le_mul hx.le hd (Real.sqrt_nonneg _) (hx.nn.trans hx.le)).trans (gain hn)
  have hh' := (mul_le_mul hc.le hf (mul_nonneg (Real.rpow_nonneg hp.le _)
    (Real.rpow_nonneg hp.le _)) (hc.nn.trans hc.le)).trans (gain hn)
  exact (add_le_add hh hh').trans (by
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _))) (by norm_num))


end
end NewtonI.Fan
