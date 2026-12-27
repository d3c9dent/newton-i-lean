import NewtonI.Pins.Layer
import NewtonI.Pins.AngularMass
import NewtonI.Pins.AngularTail

/-! Uniform numerical estimates for every possible occupied graph slot. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest


lemma all_upto {k : ℕ} {p : ℕ → ℕ → Prop}
    (h : ∀ i ≤ k, ∀ᶠ n in atTop, p i n) :
    ∀ᶠ n in atTop, ∀ i ≤ k, p i n := by
  have he : ∀ᶠ n in atTop, ∀ i : Fin (k+1), p i.val n :=
    eventually_all.mpr (fun i => h i.val (Nat.le_of_lt_succ i.isLt))
  filter_upwards [he] with n hn i hi
  exact hn ⟨i,Nat.lt_succ_of_le hi⟩

lemma pin_chi_bounds (bg : Background) {i : ℕ} (hi : i ≤ (Gcut bg) + 1) :
    d2 bg < (pinParam bg i).chi / 200 ∧ (pinParam bg i).chi ≤ chiMin bg := by
  change d2 bg < pinLevels bg i / 1000 / 200 ∧ pinLevels bg i / 1000 ≤ nu bg / 1000
  constructor
  · have h := (pinLevels_strictAnti bg) (show i < (Gcut bg) + 2 by omega)
    linarith only [d2_le_pin bg,h]
  · exact div_le_div_of_nonneg_right (pin_level_le bg i) (by norm_num)

lemma pin_kappa_small (bg : Background) {err : ℝ} (herr : 0 < err) :
    kappa bg err < d2 bg ∧ kappa bg err * (centrePow bg : ℝ) ≤ d2 bg := by
  have h := kappa_pin_budget bg herr
  have hk := kappa_pos bg herr
  have hp : (1:ℝ) ≤ (Settings.power bg.p : ℝ) := by
    exact_mod_cast (show 1 ≤ Settings.power bg.p by unfold Settings.power; omega)
  unfold centrePow
  push_cast
  constructor <;> nlinarith only [h,hk,mul_le_mul_of_nonneg_right hp hk.le]

namespace Trial
variable {A : Cover.Family} (R : Trial A) {e : Edge A.n}

/-- These facts have a common threshold, including the smallness of the
ordinary centre displacement relative to the layer width. -/
structure PinFacts (bg : Background) (i : ℕ) : Prop where
  index : i ≤ (Gcut bg)
  matched : profilePower A = bg.p
  base : 3456002 ≤ A.b
  small : A.b ^ centrePow bg ≤ R.N ^ d2 bg
  sizes : R.G.Sizes (pinParam bg i) R.K
  iso : ∀ e, R.G.isolated (pinParam bg i) e ↔ R.G.isolated R.L e
  chi : (pinParam bg i).chi ≤ R.L.chi
  floor : A.b ≤ R.N ^ pinLevels bg (i+1)
  margin : 884736000 ≤ R.N ^ pinLevels bg i
  shrink : R.N ^ d2 bg * R.N ^ (-3 * pinLevels bg i + (pinParam bg i).chi) ≤
    R.N ^ (-pinLevels bg i) / 16
  isolated : (3456002 + R.K * R.N ^ d2 bg) * R.N ^ (-(pinParam bg i).chi) ≤
    R.N ^ (-(pinParam bg i).chi / 2) / 8
  rest : ∀ e, offAngleMomentBound R e (d2 bg) ≤ R.N ^ (-(pinParam bg i).chi / 2) / 8

lemma pin_numeric (bg : Background) {i : ℕ} (hi : i ≤ (Gcut bg)) :
    ∀ᶠ n : ℕ in atTop, let N := (n:ℝ)
      let χ := (pinParam bg i).chi
      let v := pinLevels bg i
      884736000 ≤ N ^ v ∧ N ^ d2 bg * N ^ (-3*v+χ) ≤ N ^ (-v) / 16 ∧
      16 * 3456002 ≤ N ^ (χ / 2) ∧ 16 * 288 * N ^ (χ / 160) ≤ N ^ (χ / 2) := by
  let χ := (pinParam bg i).chi
  let v := pinLevels bg i
  have hc : 0 < χ := (pinParam bg i).chi_pos
  have hv : 0 < v := pinLevels_pos bg i
  have he : d2 bg + (-3*v+χ) < -v := by
    have hh := pin_d2_small bg (i:=i) (by omega)
    change d2 bg + (-3*v+v/1000) < -v
    linarith only [hh,hv]
  filter_upwards [eventually_const_mul_rpow_le (c:=884736000) hv,
    eventually_const_mul_rpow_le (c:=16) he,
    eventually_const_mul_rpow_le (c:=16*3456002) (half_pos hc),
    eventually_const_mul_rpow_le (c:=16*288) (show χ/160 < χ/2 by linarith only [hc]),
    eventually_ge_atTop 1] with n h1 h2 h3 h4 hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Real.rpow_zero, mul_one] at h1 h3
  refine ⟨h1,?_,h3,h4⟩
  rw [← Real.rpow_add hp]
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).mpr ((mul_comm _ _).le.trans h2)

theorem pinFacts_eventual (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr → R.Stopped →
      ∀ i ≤ (Gcut bg), R.PinFacts bg i := by
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ i ≤ (Gcut bg), ∀ {A : Cover.Family}, A.n = n →
      Matches bg A n → ∀ R : Trial A, R.q = qChoice bg err herr → R.Stopped →
      R.PinFacts bg i by
    filter_upwards [h] with n hn A ha hm R hq s i hi
    exact hn i hi ha hm R hq s
  apply all_upto
  intro i hi
  let P := pinParam bg i
  have hc := (pin_chi_bounds bg (i:=i) (by omega)).1
  have hd := d2_pos bg
  filter_upwards [eventually_offAngle_eighth bg herr, pin_numeric bg hi,
    (qChoice bg err herr).grows 3456002,
    tendsto_natCast_atTop_atTop.eventually (Local.Edges.sizes_eventual P),
    eventually_const_mul_rpow_le (c:=288) (show d2 bg / 4 < P.chi by linarith only [hc,hd])]
    with n hrest hnum hb hsz hk
  intro A hn hm R hq s
  have hN : (n:ℝ) = R.N := by rw [← hn]; rfl
  rw [hN] at hnum hsz hk
  rw [← hn, ← hq, ← R.scale] at hb
  obtain ⟨hmarg,hshrink,hC,hK⟩ := hnum
  have hL := R.L_eq bg herr hq
  have iso : ∀ e, R.G.isolated P e ↔ R.G.isolated R.L e := by
    intro e
    rw [hL]; rfl
  have hchi : P.chi ≤ R.L.chi := by
    rw [hL]
    exact (pin_chi_bounds bg (i:=i) (by omega)).2
  have hbpow : A.b = R.N ^ kappa bg err := by rw [R.scale,hq]; rfl
  have hsmall := pin_kappa_small bg herr
  have hK0 := R.K_le_pow bg herr hm hq
  have hpow : R.K * R.N ^ d2 bg ≤ 288 * R.N ^ (P.chi / 160) := by
    refine (mul_le_mul_of_nonneg_right hK0 (Real.rpow_nonneg R.nn.le _)).trans ?_
    rw [mul_assoc, ← Real.rpow_add R.nn]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le R.one
      (by linarith only [hc,hd] : d2 bg / 4 + d2 bg ≤ P.chi / 160)) (by norm_num)
  have sizes := R.sizes s
  refine ⟨hi,matches_profile hm,hb,?_,?_,iso,hchi,?_,hmarg,hshrink,
    offAngle_term1_le R.one hC hK hpow,?_⟩
  · rw [hbpow, ← Real.rpow_mul_natCast R.nn.le]
    exact Real.rpow_le_rpow_of_exponent_le R.one hsmall.2
  · exact ⟨sizes.one,hK0.trans hk,hsz.1,hsz.2.1,hsz.2.2.1,hsz.2.2.2,
      sizes.scale, fun e he => sizes.profiles e ((iso e).mp he)⟩
  · rw [hbpow]
    have h := pin_d2_small bg (i:=i+1) (by omega)
    exact Real.rpow_le_rpow_of_exponent_le R.one
      (by linarith only [hsmall.1,h,hd])
  · intro e
    refine (hrest R hn hm hq (e:=e)).trans ?_
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have v := (pin_chi_bounds bg (i:=i) (by omega)).2
    exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith only [v])

end Trial
end
end NewtonI.Physical
