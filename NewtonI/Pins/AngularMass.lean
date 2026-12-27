import NewtonI.Pins.Forest

/-! §6.2. Uniform full moment at a strongly centred measurement. -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 3600
open Pair Weights Particles Prefix Passage CoulombR3.Section2 NewtonI.Occupation
open scoped Classical Sym2
variable {A : Cover.Family} (R : Trial A) {e : Edge A.n}

open Timing

lemma pin_strong_centre {bg : Background} {Mp : ℕ} (P : R.Prescribed Mp)
    (iq : PairId A.n → Prop) {l : PairId A.n} {t : ℝ}
    (hs : R.Stopped) (ha : R.G.angle R.L (R.label l))
    (ht : t ∈ R.goodQ bg P iq l) :
    |max t 0 - R.G.τ (R.label l)| ≤ A.b ^ centrePow bg * R.G.h (R.label l) := by
  have hw : R.N ^ (-(1:ℝ)/10) ≤ R.G.w (R.label l) :=
    (Real.rpow_le_rpow_of_exponent_le R.one
      (show -(1:ℝ)/10 ≤ 1/3 - 3*R.L.chi by
        have := R.L.chi_le_ten_neg4
        norm_num at this
        linarith)).trans (R.angle_weight_lower hs ha)
  have req : R.strongCentreReq P l := ⟨ha.1, hw, Or.inr (Or.inr ha.2)⟩
  simp only [goodQ, if_pos req] at ht
  have h : t ∉ strongCentreBad R (R.label l) bg := ht.2
  simp only [strongCentreBad, Set.mem_setOf_eq, not_lt] at h
  have hwid : (R.G.path (R.label l)).width (R.G.τ (R.label l)) = R.G.h (R.label l) := rfl
  rw [hwid] at h
  exact pos_part_center_le (R.G.nearest (R.label l)).1 h

lemma pin_K_bound {bg : Background} (hm : profilePower A = bg.p)
    (hb : 2 ≤ A.b) : R.K ≤ A.b ^ centrePow bg := by
  rw [R.K_power, hm, centrePow, pow_add, mul_comm (288:ℝ)]
  have h : (288:ℝ) ≤ A.b^10 :=
    (show (288:ℝ) ≤ 2^10 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hb 10)
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith) _)

lemma pin_mass_algebra {K b : ℝ} {c : ℕ} (hb : 3456002 ≤ b)
    (hc : 1 ≤ c) (hk : K ≤ b ^ c) :
    (3456002 + K * b ^ c) * b ^ c ≤ b ^ (3*c+4) / 8 := by
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 ≤ b := zero_le_one.trans hb1
  have hp := one_le_pow₀ hb1 (n:=c)
  have hc' : 3456002 ≤ b ^ c := hb.trans (le_self_pow₀ hb1 (by omega))
  have hh : 3456002 + K * b ^ c ≤ 2 * (b ^ c * b ^ c) := by
    linarith only [hc', mul_le_mul_of_nonneg_right hk (zero_le_one.trans hp),
      mul_le_mul_of_nonneg_left hp (zero_le_one.trans hp)]
  have hb4 : 16 ≤ b^4 := (show (16:ℝ) ≤ 2^4 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ b) 4)
  refine (mul_le_mul_of_nonneg_right hh (zero_le_one.trans hp)).trans ?_
  rw [pow_add, mul_comm 3 c, pow_mul]
  linarith only [mul_le_mul_of_nonneg_left hb4 (pow_nonneg (pow_nonneg hb0 c) 3)]

lemma pin_mass_one (bg : Background) (hm : profilePower A = bg.p)
    (hb : 3456002 ≤ A.b) (s : R.Stopped) (hp : R.passing e) {π u : ℝ}
    (hc : |π - R.G.τ e| ≤ A.b ^ centrePow bg * R.G.h e)
    (hu : u ≤ R.P.s) :
    (∫ x in Icc 0 u, |x - π| * (R.G.path e).D x) ≤
      A.b ^ (3 * centrePow bg + 4) / 8 := by
  let d := R.q.κ * (centrePow bg : ℝ)
  have hpow : R.N ^ d = A.b ^ centrePow bg := by
    rw [R.scale]
    exact Real.rpow_mul_natCast R.nn.le _ _
  have hk := R.pin_K_bound hm (by linarith)
  have hθ : R.G.θ e ≤ R.N ^ (-(-d)) := by
    rw [neg_neg, hpow]
    exact ((R.sizes s).profiles e hp.1).depth.trans hk
  rw [integral_Icc_eq_integral_Ioc]
  rw [← hpow] at hc
  have h := R.single_copy_moment_isolated s hp measurableSet_Ioc
    (Ioc_subset_Ioc_right hu) hc hθ
  rw [neg_neg, hpow] at h
  exact h.trans (pin_mass_algebra hb (by unfold centrePow; omega) hk)

lemma pin_mass_both (S : Trial A) (bg : Background) (hm : profilePower A = bg.p)
    (hb : 3456002 ≤ A.b) (r : R.Stopped) (s : S.Stopped)
    (hp : R.passing e) (hp' : S.passing e) {π : ℝ}
    (hc : |π - R.G.τ e| ≤ A.b ^ centrePow bg * R.G.h e)
    (hc' : |π - S.G.τ e| ≤ A.b ^ centrePow bg * S.G.h e) :
    (∫ x in R.commonSet S, |x - π| * R.kernel S e e x) ≤
      A.b ^ (3 * centrePow bg + 4) := by
  have a := R.pin_mass_one bg hm hb r hp hc (min_le_left _ S.P.s)
  have b := S.pin_mass_one bg hm hb s hp' hc' (min_le_right R.P.s _)
  exact (R.kernel_moment_le (e := e) S π measurableSet_Icc isCompact_Icc
    (R.common_left S) (R.common_right S)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
        (by ring))

end
end NewtonI.Physical.Trial
