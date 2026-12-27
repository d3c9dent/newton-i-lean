import NewtonI.Net.Primitive

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

variable {κ β η : ℝ}
/-- Polynomial saving over the target scale for a fixed number of removed
or restored light neighbours. -/
theorem charge_eventual (J : ℝ) (hj : 0 < J)
    (h : 100*κ+β/2 < η) : ∀ᶠ n : ℕ in atTop,
    J*charge n ((n:ℝ)^κ) ((n:ℝ)^β) ≤ (n:ℝ)^(-(1/2:ℝ)+η) := by
  have h₁ := eventually_log_lt_power (sub_pos.mpr h) hj
  filter_upwards [eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually h₁] with n hn hl
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hw := one_lt_log_of_three_le hn'
  have h₂ : 0 ≤ Real.log n := (log_pos_of_three_le hn').le
  have hg : J*Real.sqrt (Real.log n) ≤ (n:ℝ)^(η-(100*κ+β/2)) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨h₂,by
      rw [sq]; exact le_mul_of_one_le_right h₂ hw.le⟩) hj.le).trans hl.le
  rw [Costs.split hp h₂,charge_one hn',Costs.root hp,← mul_assoc,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (by positivity))
    (by positivity)).trans_eq
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  congr 1
  ring

def RestoreSize (q : Settings) (B : ℕ) (β η : ℝ) (n : ℕ) :=
  (B+(q.K:ℝ)+1)*charge n (q.b n) ((n:ℝ)^β) ≤ (n:ℝ)^(-(1/2:ℝ)+η)

theorem restore_eventual (q : Settings) (B : ℕ) (h : 100*q.κ+β/2 < η) :
    ∀ᶠ n : ℕ in atTop, RestoreSize q B β η n :=
  charge_eventual _ (by positivity) h

namespace Selection
variable {A : Cover.Family} {k B : ℕ} (D : Selection A k) {t : ℝ}
theorem restore (s : D.R.Stopped) (hk : k ≤ B) (hβ : D.R.q.β ≤ β)
    (cl : D.sealedAt (D.R.N^β)) (h : RestoreSize D.R.q B β η A.n)
    (i : Fin k) (ht : t ∈ D.P.J) :
    ‖D.g i t‖ ≤ allowance A.n D.R.q.γ D.R.q.C₁ t + D.R.N^(-(1/2:ℝ)+η) := by
  apply (D.prebulk s cl (Real.rpow_le_rpow_of_exponent_le D.R.one hβ) i ht).trans
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right (show (k:ℝ)+D.R.q.K ≤ B+(D.R.q.K:ℝ)+1 by
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr hk]) (charge_nn A _)).trans
  rw [D.R.scale]
  exact h

/-- (prebulk) with a strict power saving γ/2 in the second term. -/
theorem prebulk_fine (s : D.R.Stopped) (hk : k ≤ 2*D.R.q.K)
    (cl : D.sealedAt D.R.F)
    (h : RestoreSize D.R.q (2*D.R.q.K) D.R.q.β D.R.q.β A.n)
    (i : Fin k) (ht : t ∈ D.P.J) :
    ‖D.g i t‖ ≤ allowance A.n D.R.q.γ D.R.q.C₁ t + D.R.N^(-(1/2:ℝ)+D.R.q.β) :=
  D.restore s hk le_rfl cl h i ht

end Selection

end
end NewtonI.Net
