import NewtonI.Outreach.Raw
import NewtonI.Secant.Whole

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

lemma unit_C : 1 ≤ R.C := by linarith [R.large]
lemma pos_C : 0 < R.C := zero_lt_one.trans_le R.unit_C
lemma large_power : A.b^200 ≤ R.C^5 := by
  have hk : 200 ≤ Settings.power (profilePower A)*5 := by unfold Settings.power; omega
  have hb : R.C = A.b^Settings.power (profilePower A) := by rw [R.scale]
  rw [hb,← pow_mul]
  exact pow_le_pow_right₀ A.b1 hk

lemma all_dist (s : R.Stopped) (a : R.weightSize) (e : Edge A.n) (j : ℕ) :
    (R.G.path e).distBound (dyad j) (2*R.C^5) ((R.G.path e).J ∩ (R.G.path e).shell j) := by
  by_cases hb : R.P.tiny e
  · have h : Prefix.B A*A.b^20 ≤ R.C := by rw [Prefix.B,R.scale]; exact R.ready.binary
    exact (R.G.path e).tracking_dist (R.binary_track s hb)
      (h.trans (le_self_pow₀ R.unit_C (by decide))) j
  have h₁ : 64*R.Cdist ≤ A.b^200 := by rw [R.scale]; exact a.2.le
  have h₂ : R.Cdist ≤ 2*R.C^5 := by linarith only [R.dist_pos,h₁,R.large_power]
  intro d hd
  exact (R.distfn s a.1 hb j d hd).trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hd.le) (dyad_pos _).le))

lemma out_cost {u w L Z : ℝ} (_hu : 0 ≤ u) (hw : 0 ≤ w) (hl : 0 ≤ L) (hz : 0 ≤ Z)
    (h₁ : u ≤ R.C) (h₂ : w ≤ R.C) (h₃ : L ≤ R.C) (h₄ : Z ≤ R.C) :
    u*((1+w+128*(2*R.C^5)*L^3)*Z) ≤ R.K := by
  have hc := R.pos_C
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl h₃ 3)
    (show 0 ≤ 128*(2*R.C^5) by positivity)
  have h₆ : 1+w+128*(2*R.C^5)*L^3 ≤ 258*R.C^8 := by
    linarith only [h₅,h₂,le_self_pow₀ R.unit_C (show 8 ≠ (0:ℕ) by decide),one_le_pow₀ (n:=8) R.unit_C]
  have h₇ := mul_le_mul h₁ (mul_le_mul h₆ h₄ hz (by positivity))
    (by positivity : 0 ≤ (1+w+128*(2*R.C^5)*L^3)*Z) hc.le
  apply h₇.trans
  rw [show R.C*(258*R.C^8*R.C) = 258*R.C^10 by ring]
  exact Edges.common_le R.unit_C (by decide) (by norm_num)

/-- Eq. outreach for every edge. The shell proof applies the ordered
inverse-cube estimate directly at radius b/U. -/
theorem outreach (s : R.Stopped) (a : R.weightSize) (e : Edge A.n)
    {b : ℝ} (hb : 0 < b) :
    (R.G.extra e).ω.μ.real ((R.G.path e).out b) ≤ R.K/(R.N*b^2) := by
  let P := R.G.path e
  let E := R.G.extra e
  have hl : 0 ≤ P.L := zero_le_one.trans P.LL.le
  have hc := R.pos_C
  have hw := P.out_raw (c:=2*R.C^5) (by positivity) hb
    (R.P.duration.trans A.D.B.hT_le_one) (R.all_dist s a e)
  apply (E.apply_upper (P.out_meas b)).trans
  apply (mul_le_mul_of_nonneg_left hw E.R_pos.le).trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (R.out_cost E.R_pos.le (inv_pos.mpr P.length).le hl
    (inv_pos.mpr P.ZZ).le (R.enhance e) R.ready.block R.ready.log R.ready.cost)
    (mul_pos P.nn (pow_pos hb 2)).le

end
end NewtonI.Physical.Trial
