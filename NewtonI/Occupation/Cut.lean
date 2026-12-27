import NewtonI.Physical.Local

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Occupation
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500

/-! For a path with at most K retained neighbours the cost of one
remaining passage, including the factor in the tail bound, is U/D. -/
def D (K : ℕ) := 100000*((K:ℝ)+1)
def C₂ (K : ℕ) := (28800*D K)^3
def window (N U : ℝ) (K : ℕ) := C₂ K/(N*U^3)
def floor (n : ℕ) (lam : ℝ) := scale n*(n:ℝ)^(10*lam)
def Light (q : Settings) (n : ℕ) :=
  D q.K * (q.b n)^40 ≤ (n:ℝ)^(10*q.test.lam)

variable {K n : ℕ} {N U : ℝ}
lemma D_pos (K : ℕ) : 0 < D K := by unfold D; positivity
lemma C₂_pos (K : ℕ) : 0 < C₂ K := pow_pos (mul_pos (by norm_num) (D_pos K)) _
lemma window_pos (hn : 0 < N) (hu : 0 < U) (K : ℕ) :
    0 < window N U K := div_pos (C₂_pos K) (by positivity)
lemma floor_pos (hn : 0 < n) (l : ℝ) : 0 < floor n l :=
  mul_pos (scale_pos hn) (by positivity)

lemma tail_identity (hn : 0 < N) (hu : 0 < U) (K : ℕ) :
    28800*(N*window N U K)^((-1:ℝ)/3) = U/D K := by
  have hd := D_pos K
  have he : N*window N U K = (28800*D K/U)^3 := by
    rw [window,C₂,div_pow]
    field_simp
  rw [he,← Real.rpow_natCast_mul (by positivity : 0 ≤ 28800*D K/U),
    show ↑(3:ℕ)*((-1:ℝ)/3) = -1 by norm_num,Real.rpow_neg_one]
  field_simp

lemma total (hu : 0 < U) (K : ℕ) :
    2*(U/D K)+(K:ℝ)*(2*(U/D K)) ≤ U/2000 := by
  have hd := D_pos K
  field_simp
  unfold D
  linarith [Nat.cast_nonneg (α:=ℝ) K]

lemma light_eventual (q : Settings) {p p₁ : ℕ} (h : q.Fits p p₁) :
    ∀ᶠ n : ℕ in atTop, Light q n := by
  have hl : q.κ*↑(40:ℕ) < 10*q.test.lam := by
    have he := h.impulse
    unfold LocalTestParams.rho LocalTestParams.sigma at he
    push_cast
    linarith [q.hk]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Local.Edges.eventually_power (D_pos q.K).le hl)] with n hn
  unfold Light Settings.b
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  exact hn

end
end NewtonI.Occupation
