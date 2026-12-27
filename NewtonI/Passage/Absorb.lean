import NewtonI.Passage.Arc

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

lemma initial_bound :
    P.r 0 + ‖P.u 0‖ + P.fall 0 + 2*P.I ≤ (2*P.M+1)*(P.Q+P.I) := by
  linarith [P.r₀,P.v₀,P.initial_fall,P.QQ,P.II,mul_le_mul_of_nonneg_right P.support P.II]

lemma δ_small : P.δ * coarse P.H ≤ 1/2 := by
  have h1 := coarse_one P.HH
  have h2 : coarse P.H ≤ P.K := by
    unfold K incidentC
    linarith [mul_le_mul_of_nonneg_left P.support (show 0 ≤ coarse P.H by linarith)]
  have hh := (h2.trans P.BB).trans (show P.B ≤ P.B^2 by nlinarith [P.B_one])
  linarith [P.small,P.short,mul_le_mul_of_nonneg_left hh P.fraction]

lemma pre_bound (ht : t ∈ P.J₀) :
    scaleAt P.m P.y P.u P.g t ≤ P.K/2*(P.Q+P.I) + coarse P.H * P.G := by
  have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.orbit.time P.duration 2) P.HH).trans
    P.window
  have h := coarse_scale P.orbit P.one hh P.primitive (add_le_add P.initial_bound (le_refl P.G)) ht
  apply h.trans_eq
  unfold K incidentC
  ring

theorem G_absorb : P.G ≤ P.δ * (P.K*(P.Q+P.I)) := by
  obtain ⟨t,ht,h⟩ := P.isolated
  have hq : q P.n (P.y t) (P.u t+P.g t) ≤ scaleAt P.m P.y P.u P.g t := by
    rw [scale_eq]; exact min_le_right _ _
  linarith [mul_le_mul_of_nonneg_left (hq.trans (P.pre_bound ht)) P.fraction,
    mul_le_mul_of_nonneg_right P.δ_small P.GG]

theorem incident_bound (ht : t ∈ P.J₀) :
    scaleAt P.m P.y P.u P.g t ≤ P.K*(P.Q+P.I) := by
  have hh := coarse_one P.HH
  have hk := zero_le_one.trans P.KK
  linarith [P.pre_bound ht,mul_le_mul_of_nonneg_left P.G_absorb (show 0 ≤ coarse P.H by linarith),
    mul_le_mul_of_nonneg_right P.δ_small (mul_nonneg hk (add_nonneg P.QQ.le P.II))]

lemma budget_bound : P.K*(P.Q+P.I) ≤ P.B*P.Q := by
  unfold B budget
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (show P.Q+P.I ≤ (1+P.b^100)*P.Q by
    linarith [P.impulse]) (zero_le_one.trans P.KK)

lemma budget_G : P.G * P.B ≤ (P.T/10^6)*P.Q := by
  have h := P.G_absorb.trans (mul_le_mul_of_nonneg_left P.budget_bound P.fraction)
  linarith [mul_le_mul_of_nonneg_right h (zero_le_one.trans P.B_one),
    mul_le_mul_of_nonneg_right P.small P.QQ.le]

lemma G_tiny : P.G ≤ (P.T/10^6)*P.Q :=
  (le_mul_of_one_le_right P.GG P.B_one).trans P.budget_G

lemma G_small : P.G ≤ P.Q/10^6 := by
  linarith [P.G_tiny,mul_le_mul_of_nonneg_right P.short P.QQ.le,P.QQ]

lemma G_product {x : ℝ} (h : x ≤ P.B*P.Q) : P.G*x ≤ P.Q^2/10^6 := by
  have h₁ := mul_le_mul_of_nonneg_left h P.GG
  linarith [mul_le_mul_of_nonneg_right P.budget_G P.QQ.le,
    mul_le_mul_of_nonneg_right P.short (sq_nonneg P.Q),sq_nonneg P.Q]

lemma G_I : P.G*P.I ≤ P.Q^2/10^6 :=
  P.G_product ((le_add_of_nonneg_left P.QQ.le).trans
    ((le_mul_of_one_le_left (add_nonneg P.QQ.le P.II) P.KK).trans P.budget_bound))

lemma v_bound (ht : t ∈ P.J₀) : ‖P.v t‖ ≤ P.K*(P.Q+P.I) :=
  (le_add_of_nonneg_left (norm_nonneg (P.y t))).trans
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (P.incident_bound ht))

lemma depth_bound : P.θ ≤ 1 / Real.sqrt P.b + P.K*(1 + P.I / P.Q) * (P.I / P.Q) := by
  have h₁ := P.start_energy
  have h₂ := inverse_increment P.orbit
    (mul_nonneg (zero_le_one.trans P.KK) (add_nonneg P.QQ.le P.II)) (fun t ht => P.v_bound ht)
    P.nearest
  unfold θ
  have hq := P.QQ
  refine (div_le_div_of_nonneg_right (h₂.trans (add_le_add h₁ le_rfl)) (sq_nonneg _)).trans_eq ?_
  change (P.Q^2 / Real.sqrt P.b + P.K*(P.Q+P.I)*P.I)/P.Q^2 = _
  have hb := P.b_pos
  field_simp

lemma depth_small {z : ℝ} (hz : P.I ≤ z*P.Q) (hz' : z ≤ 1) :
    P.θ ≤ 1 / Real.sqrt P.b + 2*P.K*z := by
  have he := (div_le_iff₀ P.QQ).mpr hz
  refine P.depth_bound.trans (add_le_add le_rfl ?_)
  exact mul_le_mul (show P.K*(1+P.I/P.Q) ≤ 2*P.K by
    linarith [mul_le_mul_of_nonneg_left (he.trans hz') (zero_le_one.trans P.KK)]) he
    (div_nonneg P.II P.QQ.le) (by linarith [P.KK])

end Arc

end
end NewtonI.Passage
