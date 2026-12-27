import NewtonI.Net.Counts

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ}

/-- Uniform lower bound on every interparticle distance, with the depth
exponent from the depth stopping criterion. -/
theorem inverse_bound (s : R.Stopped) (a : R.traceSize) (e : Edge A.n)
    (ht : t ∈ R.P.J) : R.invR e t ≤ R.N * R.N^R.q.df := by
  have h₀ : R.N ≤ R.N*R.N^R.q.df :=
    le_mul_of_one_le_right R.nn.le (Real.one_le_rpow R.one R.q.hf.le)
  have hl := R.L.hlam_lt
  norm_num at hl
  by_cases hb : R.P.tiny e
  · have h := ((R.tracked s hb).1 t ht).1
    have hr := R.P.rr e.ne ht
    have hs : 0 < A.S := A.D.hs
    have h' : R.invR e t ≤ A.b^20*A.S⁻¹ := by
      change (R.P.r e.l e.r t)⁻¹ ≤ _
      field_simp
      linarith only [hs,h]
    apply h'.trans
    apply le_trans _ h₀
    apply (mul_le_mul_of_nonneg_right (R.b_lam (by decide)) (inv_pos.mpr hs).le).trans
    rw [Cover.Family.S,A.scale,Pair.scale]
    change R.N^R.L.lam * (R.N^(-(1:ℝ)/3))⁻¹ ≤ R.N
    rw [← Real.rpow_neg R.nn.le,← Real.rpow_add R.nn]
    exact Real.rpow_le_self_of_one_le R.one (by linarith)
  by_cases hi : R.G.isolated R.L e
  · let h : R.passing e := ⟨hi,hb⟩
    have h₁ := (R.max_fall s h ht).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (show R.G.Q e ≤ 1 by rw [← R.arc_Q s h]; exact (R.arc s h).Q_one))
    have he := pow_le_pow_left₀ ((R.arc s h).fall_pos ht).le h₁ 2
    rw [(R.arc s h).fall_sq, Real.sq_sqrt (R.G.θ_pos e).le] at he
    exact (inv_mul_le_iff₀ R.nn).mp (show R.N⁻¹ * R.invR e t ≤ R.N^R.q.df from
      he.trans (R.penetration s h))
  exact (R.weak_inverse s a hi ht).trans
    ((Real.rpow_le_self_of_one_le R.one (by linarith)).trans h₀)

lemma density_bound (s : R.Stopped) (a : R.traceSize) (e : Edge A.n)
    (ht : t ∈ R.P.J) : (R.N * R.P.r e.l e.r t ^ 3)⁻¹ ≤ (R.N^2)^2 := by
  have he := (R.inverse_bound s a e ht).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le R.one R.q.shallow).trans R.scale.ge) R.nn.le)
  have hb : A.b^3 ≤ R.N := (R.b_lam (by decide)).trans (Real.rpow_le_self_of_one_le
    R.one (by have h := R.L.hlam_lt; norm_num at h; linarith))
  rw [mul_inv,← inv_pow]
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_pos.mpr (R.P.rr e.ne ht)).le he _) (inv_pos.mpr R.nn).le).trans
  rw [mul_pow]
  have hn := R.nn
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (pow_pos hn _).le)
    (inv_pos.mpr hn).le).trans
  field_simp
  nlinarith [R.one]

end
end NewtonI.Physical.Trial
