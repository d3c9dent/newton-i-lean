import CoulombR3.Section3.SpreadBins
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume Lag
variable {B : ExtendedBackground} {L : RoughSpatialField}
  {data : RoughFieldData B.Tbar B.T}
  {T R a A d b C r u s D₁ p q t W U Q : ℝ} {z : PhasePoint} {j : RoughPin} {K : ℝ≥0∞}

lemma floor_velocity (h : 1 ≤ N) (hr_pos : 0 < r) (hu : 0 ≤ u) :
    N ^ (-(1 / 3 : ℝ)) ≤ FreePin.q N r u := by
  have hN_pos : 0 < N := by linarith
  refine le_min (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)) ?_
  have hsum_nn : 0 ≤ r + (Real.sqrt (N * r))⁻¹ := by positivity
  -- `(r + (Nr)^{-1/2})³ ≥ 3 r (Nr)⁻¹ = 3/N ≥ 1/N`.
  have hcube : (N ^ (-(1 / 3 : ℝ))) ^ 3 ≤ (r + (Real.sqrt (N * r))⁻¹) ^ 3 := by
    have hpow : (N ^ (-(1 / 3 : ℝ))) ^ 3 = N⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num [Real.rpow_neg_one]
    rw [hpow]
    have hsq : ((Real.sqrt (N * r))⁻¹) ^ 2 = (N * r)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (mul_pos hN_pos hr_pos).le]
    have hterm : 3 * r * ((Real.sqrt (N * r))⁻¹) ^ 2 = 3 * N⁻¹ := by
      rw [hsq]; field_simp [ne_of_gt hN_pos, ne_of_gt hr_pos]
    have hexp : (r + (Real.sqrt (N * r))⁻¹) ^ 3 =
        r ^ 3 + 3 * r ^ 2 * (Real.sqrt (N * r))⁻¹ +
        3 * r * ((Real.sqrt (N * r))⁻¹) ^ 2 +
        ((Real.sqrt (N * r))⁻¹) ^ 3 := by ring
    have h1 : 0 ≤ r ^ 3 := by positivity
    have h2 : 0 ≤ 3 * r ^ 2 * (Real.sqrt (N * r))⁻¹ := by positivity
    have h3 : 0 ≤ ((Real.sqrt (N * r))⁻¹) ^ 3 := by positivity
    have hNinv : 0 < N⁻¹ := inv_pos.mpr hN_pos
    linarith
  have hle : N ^ (-(1 / 3 : ℝ)) ≤ r + (Real.sqrt (N * r))⁻¹ := by
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt hsum_nn (by norm_num : 3 ≠ 0)
    linarith
  linarith



lemma physical_mark {c : ℝ} (l : 3 ≤ N) (r : 1 ≤ R) (p : 0 < c)
    (h : z ∈ FreePin.phase N c R) : TreeVolume.Mark N R z := by
  have m := (div_pos p (by linarith : 0 < N)).trans_le h.1
  exact ⟨l,r,m,floor_velocity (by linarith) m (norm_nonneg _),h.2.1,h.2.2⟩

def tall (R : ℝ) := (R+8)^2

structure Sample (N c R T a A : ℝ) : Prop where
  big : 3 ≤ N
  min : 0 < c
  rad : 1 ≤ R
  csmall : N^(-3:ℝ) ≤ c/N
  fits : tall R ≤ N^(3:ℝ)
  start : 0 < a
  stop : 0 < T
  pay : 0 < A

lemma sampled {c : ℝ} (hc : 0 < c) (hr : 1 ≤ R) (ap : 0 < a) (tp : 0 < T) (pp : 0 < A) :
    ∀ᶠ n : ℕ in atTop, Sample n c R T a A := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (tall R)),
    (tendsto_rpow_neg_atTop (show (0:ℝ)<2 by norm_num) |>.comp
     tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hc)] with n g m y
  refine ⟨g,hc,hr,?_,le_trans m (Real.self_le_rpow_of_one_le (by linarith) (by norm_num)),ap,tp,pp⟩
  have h : 0 < (n:ℝ) := by linarith
  rw [le_div_iff₀ h,← Real.rpow_add_one h.ne',show (-3:ℝ)+1 = -2 by norm_num]
  exact le_of_lt y

end
end CoulombR3.Section3.Spread
