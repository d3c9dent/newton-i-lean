import CoulombR3.Section3.MomentSyncBudget
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}

variable {K a v Δ x : ℝ} {k : ℕ} {j : LocalEdge P}

/-- Data of one cycle, expressed at one path edge. All three quantile
conditions below will be obtained from the actual cycle span. -/
structure Lag (B : ExtendedBackground) (A a Δ : ℝ) (e j : LocalEdge P) : Prop where
  threshold : P.N^(-a) < Pins.weight B A e
  order : Pins.weight B A e ≤ Pins.weight B A j
  test : Δ * Pins.weight B A e ≤ P.N^(-2*a)
  gap : |middle B A j - middle B A e| ≤ Δ
  interval : ∀ y ∈ mid B A j, |y - middle B A e| ≤ Δ
  width : edgeQ j B.T B.Tbar A P.t₁ (3/4) - edgeQ j B.T B.Tbar A P.t₁ (1/4) ≤ Δ

namespace Lag
variable (h : Lag B A a Δ e j)
include h

lemma nonneg : 0 ≤ Δ := (abs_nonneg _).trans h.gap

lemma small : Δ ≤ P.N^(-a) := by
  have np := P.hN
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos np (-a))
  refine (mul_le_mul_of_nonneg_left h.threshold.le h.nonneg).trans (h.test.trans_eq ?_)
  rw [← Real.rpow_add np,show -a + -a = -2*a by ring]

lemma centre (L : Lane P B u p A d M) (s : SyncBudget p u k K A d a v P.N)
    (iso : j.IsolatedAtSpeed B.toVlasovBackground u.ε) : centred B u A j := by
  have hn : 1 ≤ P.N := by linarith [L.table.large]
  exact ⟨iso, (Real.rpow_le_rpow_of_exponent_le hn (show (-1/10:ℝ) ≤ -a by
    linarith [s.amax])).trans (h.threshold.le.trans h.order)⟩

lemma unpaired (L : Lane P B u p A d M) (r : Alignment P B u p A K)
    (s : SyncBudget p u k K A d a v P.N) (hv : v ≤ p.nu) :
    P.N^(-(1/3:ℝ)+v) < j.initialScale := by
  by_contra! slow
  have n1 : 1 ≤ P.N := by linarith [L.table.large]
  have iso := (L.tests.fusion j (slow.trans (Real.rpow_le_rpow_of_exponent_le n1
    (add_le_add le_rfl hv)))).1
  obtain ⟨F,z⟩ := (L.table.peak j).mpr iso
  obtain ⟨q,_,_,_,θ,_⟩ := u.peak_fits z
  have bound := (localFuse_profile j F B.hT B.hTbar L.table.pos L.table.large
    L.table.maxTime s.vmax q slow u.ht θ).2.2.1
  have w := r.wide j (h.centre L s iso)
  simp only [Calibration.width,z,Option.elim_some] at w
  exact not_le_of_gt s.paired (bound.trans (w.trans
    (mul_le_mul_of_nonneg_left (h.width.trans h.small) (mul_nonneg r.pos.le (sq_nonneg _)))))

lemma ratio (L : Lane P B u p A d M) (r : Alignment P B u p A K)
    (s : SyncBudget p u k K A d a v P.N)
    (hx : L.Allowed j x) (iso : j.IsolatedAtSpeed B.toVlasovBackground u.ε) :
    |x - middle B A e| ≤ growth K d P.N * Δ := by
  have c := h.centre L s iso
  have first : |x-u.centre B j| ≤ P.N^d * u.width B j := hx.2.1 c
  have other : |middle B A j-u.centre B j| ≤ P.N^d * u.width B j :=
    (L.allowed_median j).2.1 c
  have b := (r.wide j c).trans (mul_le_mul_of_nonneg_left h.width (mul_nonneg r.pos.le (sq_nonneg _)))
  have l : 1 ≤ Real.log P.N^2 := by nlinarith [one_lt_log_of_three_le L.table.large]
  have t : 1 ≤ P.N^d := Real.one_le_rpow (by linarith [L.table.large]) L.table.decay.le
  have big := le_mul_of_one_le_left h.nonneg (one_le_mul_of_one_le_of_one_le l t)
  have cmp := mul_le_mul_of_nonneg_left b (Real.rpow_nonneg P.hN.le d)
  unfold growth
  linarith only [abs_sub_le x (middle B A j) (middle B A e),
    abs_sub_le x (u.centre B j) (middle B A j),abs_sub_comm (u.centre B j) (middle B A j),
    first,other,big,cmp,h.gap]
end Lag

end
end CoulombR3.Section3.PinMoment
