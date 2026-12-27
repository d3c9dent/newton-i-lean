import NewtonI.Passage.Integration

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Side
variable {P : Arc} (J : Side P) {x d : ℝ}

lemma c {f : ℝ → ℝ} (hf : ContinuousOn f P.J₀) :
    ContinuousOn (fun z => f (J.t z)) (Icc 0 J.l) :=
  hf.comp J.ct.continuousOn (fun _ h => J.mem _ h)

lemma linear (h : x ∈ Icc 0 J.l) : P.Q*x ≤ 120*P.r (J.t x) := by
  simpa only [J.dist x h] using (P.lower (J.mem x h)).1
lemma cube (h : x ∈ Icc 0 J.l) : P.m*x^2 ≤ 3200*P.r (J.t x)^3 := by
  have he := (P.lower (J.mem x h)).2
  rwa [← sq_abs (J.t x-P.τ),J.dist x h] at he

lemma flat_i (h : x ∈ Icc 0 J.l) : P.i (J.t x) ≤ P.m / P.p^2 :=
  (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos P.pp 2)
    (pow_le_pow_left₀ P.pp.le (P.minimal _ (J.mem x h)) 2)) P.mm.le).trans_eq
      (div_eq_mul_inv _ _).symm

lemma flat_D (h : x ∈ Icc 0 J.l) : P.D (J.t x) ≤ P.m / P.p^3 :=
  (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos P.pp 3)
    (pow_le_pow_left₀ P.pp.le (P.minimal _ (J.mem x h)) 3)) P.mm.le).trans_eq
      (div_eq_mul_inv _ _).symm

lemma linear_i (h : x ∈ Icc 0 J.l) (hx : 0 < x) :
    P.i (J.t x) ≤ (120^2*P.m/P.Q^2)*(x^2)⁻¹ := by
  have hr := P.rr (J.mem x h)
  have hq := P.QQ
  have hm := P.mm
  change P.m*(P.r (J.t x)^2)⁻¹ ≤ _
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
  field_simp
  linarith [pow_le_pow_left₀ (by positivity) (J.linear h) 2]

lemma linear_D (h : x ∈ Icc 0 J.l) (hx : 0 < x) :
    P.D (J.t x) ≤ (120^3*P.m/P.Q^3)*(x^3)⁻¹ := by
  have hr := P.rr (J.mem x h)
  have hq := P.QQ
  have hm := P.mm
  unfold Arc.D
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
  field_simp
  linarith [pow_le_pow_left₀ (by positivity) (J.linear h) 3]

lemma parab_i (h : x ∈ Icc 0 J.l) (hx : 0 < x) :
    P.i (J.t x) ≤ (225*P.S)*x^(-(4:ℝ)/3) := by
  have hr := P.rr (J.mem x h)
  have hs := P.SS
  have he := J.cube h
  rw [← show P.S^3 = P.m from scale_cube _] at he
  change P.m*(P.r (J.t x)^2)⁻¹ ≤ _
  rw [← show P.S^3 = P.m from scale_cube _]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 3 ≠ (0:ℕ) by decide)).mp
  rw [mul_pow (225*P.S),← Real.rpow_mul_natCast hx.le,show -(4:ℝ)/3*↑(3:ℕ) = -4 by norm_num,
    Real.rpow_neg hx.le,Real.rpow_ofNat]
  field_simp
  linarith [pow_le_pow_left₀ (by positivity) he 2,pow_pos hr 6]

lemma linear_moment (h : x ∈ Icc 0 J.l) (hx : 0 < x) :
    P.moment (J.t x) ≤ (120^3*P.m/P.Q^3)*(x^2)⁻¹ := by
  rw [Arc.moment,J.dist x h]
  exact (mul_le_mul_of_nonneg_left (J.linear_D h hx) hx.le).trans_eq (by field_simp)

lemma parab_moment (h : x ∈ Icc 0 J.l) (hx : 0 < x) :
    P.moment (J.t x) ≤ 3200*x⁻¹ := by
  have hr := P.rr (J.mem x h)
  rw [Arc.moment,J.dist x h,Arc.D]
  field_simp
  rw [div_eq_mul_inv]; linarith [J.cube h]

lemma flat_moment (h : x ∈ Icc 0 J.l) (hd : x ≤ d) :
    P.moment (J.t x) ≤ d*(P.m/P.p^3) := by
  rw [Arc.moment,J.dist x h]
  exact mul_le_mul hd (J.flat_D h) (P.D_nonneg _) (h.1.trans hd)

end Side

end
end NewtonI.Passage
