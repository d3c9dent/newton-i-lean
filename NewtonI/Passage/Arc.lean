import NewtonI.Passage.Incident
import NewtonI.Passage.Radius

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

/-! Physical prefixes for isolated nonbinary edges. The nearest time is
arbitrary among all minimizers. The data allow a prefix of length zero. -/

def budget (H M b : ℝ) := incidentC H M * (1 + b^100)

structure Arc where
  n : ℕ
  s : ℝ
  T : ℝ
  H : ℝ
  M : ℝ
  b : ℝ
  δ : ℝ
  G : ℝ
  τ : ℝ
  y : ℝ → R3
  u : ℝ → R3
  g : ℝ → R3
  F : ℝ → R3
  sample : 0 < n
  orbit : Orbit s (n:ℝ)⁻¹ H y u g F
  time : 0 < T
  duration : s ≤ T
  short : T ≤ 1/10
  window : H*T^2 ≤ 1/64
  base : g 0 = 0
  support : 1 ≤ M
  position : ‖y 0‖ ≤ M
  speed : ‖u 0‖ ≤ M
  nearest : τ ∈ Icc 0 s
  minimal : ∀ t ∈ Icc 0 s, ‖y τ‖ ≤ ‖y t‖
  large : 10^8 ≤ T*b
  outside : scale n * b < q n (y 0) (u 0)
  start : Real.sqrt b < n * ‖y 0‖ * (q n (y 0) (u 0))^2
  primitive : ∀ t ∈ Icc 0 s, ‖g t‖ ≤ G
  fraction : 0 ≤ δ
  isolated : ∃ t ∈ Icc 0 s, G ≤ δ*q n (y t) (u t+g t)
  impulse : total s (n:ℝ)⁻¹ y ≤ b^100*q n (y 0) (u 0)
  small : δ * budget H M b ^ 2 ≤ T/10^6

namespace Arc
variable (P : Arc) {t : ℝ}

abbrev J₀ := Icc 0 P.s
abbrev m := (P.n:ℝ)⁻¹
abbrev S := scale P.n
abbrev v (t : ℝ) := P.u t + P.g t
abbrev r (t : ℝ) := ‖P.y t‖
abbrev p := P.r P.τ
abbrev Q := q P.n (P.y 0) (P.u 0)
abbrev qAt (t : ℝ) := q P.n (P.y t) (P.v t)
abbrev fall (t : ℝ) := Real.sqrt (P.m*(P.r t)⁻¹)
abbrev I := total P.s P.m P.y
def θ := P.m * P.p⁻¹ / P.Q^2
def A := P.m / (P.p^2 * P.Q^2)
abbrev h := P.p / P.Q
abbrev K := incidentC P.H P.M
abbrev B := budget P.H P.M P.b

lemma zero : (0:ℝ) ∈ P.J₀ := P.orbit.zero
lemma one : P.s ≤ 1 := by linarith [P.duration,P.short]
lemma mm : 0 < P.m := P.orbit.mass
lemma HH : 0 ≤ P.H := P.orbit.strength
lemma MM : 0 < P.M := lt_of_lt_of_le zero_lt_one P.support
lemma GG : 0 ≤ P.G := (norm_nonneg _).trans (P.primitive 0 P.zero)
lemma II : 0 ≤ P.I := total_nonneg P.orbit
lemma SS : 0 < P.S := scale_pos P.sample
lemma rr (ht : t ∈ P.J₀) : 0 < P.r t := P.orbit.pos _ ht
lemma pp : 0 < P.p := P.rr P.nearest
lemma QQ : 0 < P.Q := P.SS.trans_le (scale_le_q P.sample (P.rr P.zero) _)
lemma Q_one : P.Q ≤ 1 := q_le_one _ _ _
lemma KK : 1 ≤ P.K := incidentC_one P.HH P.support
lemma BB : P.K ≤ P.B :=
  le_mul_of_one_le_right (zero_le_one.trans P.KK) (le_add_of_nonneg_right (by positivity))
lemma B_one : 1 ≤ P.B := P.KK.trans P.BB
lemma b_large : (10:ℝ)^8 ≤ P.b := by
  have hp : 0 < P.b := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) P.large) P.time.le
  linarith [P.large,mul_le_of_le_one_left hp.le (show P.T ≤ 1 by linarith [P.short])]
lemma b_one : 1 ≤ P.b := by linarith [P.b_large]
lemma b_pos : 0 < P.b := zero_lt_one.trans_le P.b_one
lemma nonbinary : P.S < P.Q :=
  lt_of_le_of_lt (le_mul_of_one_le_right P.SS.le P.b_one) P.outside
lemma small_mass : P.m * P.b^3 ≤ P.Q^3 := by
  rw [← show P.S^3 = P.m from scale_cube _ ,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg P.SS.le P.b_pos.le) P.outside.le 3
lemma r₀ : P.r 0 ≤ P.M * P.Q := by
  change P.r 0 ≤ P.M * min 1 _
  rw [mul_min_of_nonneg _ _ P.MM.le,mul_one]
  exact le_min P.position ((le_add_of_nonneg_right (norm_nonneg _)).trans
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity) P.support)))
lemma v₀ : ‖P.u 0‖ ≤ P.M * P.Q := speed_le_q P.support P.speed

lemma start_energy : P.m * (P.r 0)⁻¹ ≤ P.Q^2 / Real.sqrt P.b := by
  have h := P.start
  have hp : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
  have hr := P.rr P.zero
  have hb := P.b_pos
  unfold m r
  field_simp
  linarith

lemma initial_fall : P.fall 0 ≤ P.Q/100 := by
  have h : 10000 ≤ Real.sqrt P.b := (Real.le_sqrt (by norm_num) P.b_pos.le).mpr
    (by linarith [P.b_large])
  exact (Real.sqrt_le_iff).mpr ⟨div_nonneg P.QQ.le (by norm_num),
    P.start_energy.trans ((div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h).trans_eq
      (by ring))⟩
lemma initial_E : P.m * (P.r 0)⁻¹ ≤ P.Q^2/10000 := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) P.initial_fall 2
  rw [Real.sq_sqrt (mul_nonneg P.mm.le (inv_nonneg.mpr (P.rr P.zero).le))] at h
  linarith
lemma incident : 99/100*P.Q ≤ P.r 0 + ‖P.u 0‖ := by
  have h : P.Q ≤ P.r 0 + ‖P.u 0‖ + P.fall 0 := by
    unfold Q q
    rw [mul_inv_rev,mul_comm (‖P.y 0‖⁻¹)]
    exact min_le_right _ _
  linarith [P.initial_fall]

end Arc

end
end NewtonI.Passage
