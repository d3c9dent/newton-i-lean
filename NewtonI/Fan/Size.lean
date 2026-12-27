import NewtonI.Fan.Close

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

open Physical.Trial
def Room (K : ℕ) (M E : ℝ) (n : ℕ) :=
  M+E+14+28802*K ≤ (n:ℝ)^beta0

lemma room_eventual (K : ℕ) (M E : ℝ) : ∀ᶠ n in atTop, Room K M E n :=
  ((tendsto_rpow_atTop bpos).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)

lemma Room.bound {K : ℕ} {M E b : ℝ} (h : Room K M E n)
    (hm : 1 ≤ M) (he : 0 ≤ E) (hb : 1 ≤ b) (h₁ : b ≤ (n:ℝ)^beta0) :
    M+b+12 ≤ width n ∧ b+b ≤ width n ∧ 28802*K*b+E ≤ width n := by
  unfold Room at h
  have hn := hb.trans h₁
  have h₂ : (n:ℝ)^beta0*(n:ℝ)^beta0 = width n := by
    rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg _) bpos.le bpos.le,beta0,add_halves]
  have ha := (mul_le_mul h h₁ (zero_le_one.trans hb) (zero_le_one.trans hn)).trans_eq h₂
  have hk := Nat.cast_nonneg (α:=ℝ) K
  refine ⟨?_,?_,?_⟩ <;> nlinarith [mul_nonneg hk (zero_le_one.trans hb),mul_nonneg he (zero_le_one.trans hb)]

end
end NewtonI.Fan
