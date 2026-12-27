import CoulombR3.Section3.MomentSpan
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}

variable {K a v Δ x : ℝ} {k : ℕ} {j : LocalEdge P}

namespace Lag
variable (h : Lag B A a Δ e j)
include h

lemma move (L : Lane P B u p A d M) (r : Alignment P B u p A K)
    (s : SyncBudget p u k K A d a v P.N)
    (hx : L.Allowed j x) (midpoint : Pins.weak B u L.base j → x ∈ mid B A j) :
    |pin x-pin (middle B A e)| * Pins.weight B A e ≤ delay p K d a P.N := by
  have n1 : 1 ≤ P.N := by linarith [L.table.large]
  have np := P.hN
  have g : 1 ≤ growth K d P.N := by
    have l : 1 ≤ Real.log P.N^2 := by nlinarith [one_lt_log_of_three_le L.table.large]
    unfold growth
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [r.pos]) l) (Real.one_le_rpow n1 L.table.decay.le)
  have a₁ : Δ ≤ growth K d P.N * Δ := le_mul_of_one_le_left h.nonneg g
  have w := mul_le_mul_of_nonneg_left h.test (zero_le_one.trans g)
  rw [← mul_assoc] at w
  have nn : 0 ≤ Pins.weight B A e := measureReal_nonneg
  have cut : |pin x-pin (middle B A e)| ≤ |x-middle B A e| := abs_sub_posPrefixTime_le _ _
  have pay (b : |x-middle B A e| ≤ growth K d P.N * Δ) :
      |pin x-pin (middle B A e)| * Pins.weight B A e ≤ delay p K d a P.N :=
    (mul_le_mul_of_nonneg_right (cut.trans b) nn).trans (w.trans (le_add_of_nonneg_right (by positivity)))
  by_cases iso : j.IsolatedAtSpeed B.toVlasovBackground u.ε
  · exact pay (h.ratio L r s hx iso)
  by_cases weak : (j.dStar B.Tbar).real univ ≤ P.N^(-p.a/2)
  · apply pay
    exact (h.interval _ (midpoint ⟨iso,by rw [L.scale]; exact weak⟩)).trans a₁
  have late : Pins.recent B u L.base j := ⟨iso,by rw [L.scale]; exact not_le.mp weak⟩
  have w₀ := ((L.tests.classification j).resolve_left iso).resolve_left weak
  have xx := hx.2.2.1 late
  have yy := (L.allowed_median j).2.2.1 late
  have dist : |x-middle B A j| ≤ 2*P.N^(-(3/100:ℝ)) := by
    rw [abs_le]
    constructor <;> linarith [xx.1,xx.2,yy.1,yy.2]
  have raw := cut.trans ((abs_sub_le x (middle B A j) (middle B A e)).trans
    (add_le_add dist (h.gap.trans a₁)))
  apply (mul_le_mul_of_nonneg_right raw nn).trans
  unfold delay
  rw [add_mul,add_comm,Real.rpow_add np,← mul_assoc (2:ℝ)]
  exact add_le_add w (mul_le_mul_of_nonneg_left (h.order.trans w₀.1) (by positivity))

lemma bill (L : Lane P B u p A d M) (r : Alignment P B u p A K)
    (s : SyncBudget p u k K A d a v P.N) (regular : ¬ matched B u p e)
    (hx : L.Allowed j x) (midpoint : Pins.weak B u L.base j → x ∈ mid B A j) :
    first e (Icc 0 P.t₁) (pin x) ≤ perPin p K A d a P.N := by
  have fee := L.off (L.allowed_median e) regular
  refine (first_shift e L.table.h0 measurableSet_Icc (Subset.refl _) _ _).trans
    (add_le_add fee ?_)
  refine (mul_le_mul_of_nonneg_left (amount_bound L.table e (Subset.refl _))
    (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.move L r s hx midpoint)
    (mul_nonneg L.table.pos.le (log_pos_of_three_le L.table.large).le)
end Lag

end
end CoulombR3.Section3.PinMoment
