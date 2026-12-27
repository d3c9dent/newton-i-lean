import CoulombR3.Section3.MomentBase
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}


def pin (t : ℝ) := max t 0
def middle (B : ExtendedBackground) (A : ℝ) (e : LocalEdge P) :=
  edgeQ e B.T B.Tbar A P.t₁ (1/2)

lemma projected (t v : ℝ) (hv : 0 ≤ v) : |pin t - v| ≤ |t-v| := by
  simpa [pin,posPrefixTime,max_eq_left hv] using abs_sub_posPrefixTime_le t v

lemma valid_pin (t : Timetable P B u p A d M) {x : ℝ} (hx : x ∈ domain B e) :
    pin x ∈ Icc 0 P.t₁ :=
  ⟨le_max_right ..,max_le hx.2 (t.h0 ▸ P.ht)⟩

lemma unit (t : Timetable P B u p A d M) {x y : ℝ}
    (hx : x ∈ Icc 0 P.t₁) (hy : y ∈ Icc 0 P.t₁) : |x-y| ≤ 1 := by
  rw [abs_le]
  have v := t.maxTime.trans B.hT_le_one
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

lemma middle_mem (t : Timetable P B u p A d M) (e : LocalEdge P) :
    middle B A e ∈ domain B e ∧ middle B A e ∈ mid B A e ∧
      middle B A e ∈ core B A e (1/10) (9/10) := by
  have m := (t.law e).mono P.t₁
  exact ⟨((t.law e).spec P.t₁ (1/2)).1,
    ⟨m (by norm_num : (1/4:ℝ) ≤ 1/2),m (by norm_num : (1/2:ℝ) ≤ 3/4)⟩,
    m (by norm_num : (1/10:ℝ) ≤ 1/2),m (by norm_num : (1/2:ℝ) ≤ 9/10)⟩

lemma amount_bound (t : Timetable P B u p A d M) (e : LocalEdge P)
    {E : Set ℝ} (sub : E ⊆ Icc 0 P.t₁) :
    amount e E ≤ A*Real.log P.N*Pins.weight B A e :=
  mass_weight e t.h0 t.pos B.hT t.large MeasurableSet.univ sub (subset_univ _)

lemma amount_weak (t : Timetable P B u p A d M) (e : LocalEdge P)
    {E : Set ℝ} (sub : E ⊆ Icc 0 P.t₁) :
    amount e E ≤ (e.dStar B.Tbar).real univ :=
  (amount_mono t.h0 sub (Subset.refl _)).trans (mass_weak e t.h0 B.hTbar)

def recentBudget (N A σ : ℝ) :=
  2*N^(-(3/100:ℝ))*(A*Real.log N*N^(4*σ)) + A*Real.log N*N^(-(1/1000:ℝ))

lemma recent_first (t : Timetable P B u p A d M) {σ : ℝ}
    (hh : Pins.weight B A e ≤ P.N^(4*σ)) (h : Pins.recent B u p e)
    {x : ℝ} (hx : x ∈ domain B e) (hx' : x ∈ recentBand B A e) :
    first e (Icc 0 P.t₁) (pin x) ≤ recentBudget P.N A σ := by
  let E := Icc (0:ℝ) P.t₁
  let W := recentBand B A e
  have mw : MeasurableSet W := measurableSet_Icc
  have cost : 0 ≤ A * Real.log P.N := mul_nonneg t.pos.le (log_pos_of_three_le t.large).le
  have coreB := (amount_bound t e (show E ∩ W ⊆ _ from inter_subset_left)).trans
    (mul_le_mul_of_nonneg_left hh cost)
  have tail : amount e (E \ W) ≤ A*Real.log P.N*P.N^(-(1/1000:ℝ)) := by
    apply le_trans (mass_weight e t.h0 t.pos B.hT t.large mw.compl
      (show E \ W ⊆ _ from sdiff_subset) (Tbar:=B.Tbar) (fun _ h => h.2))
    unfold W
    rw [late_bad]
    exact mul_le_mul_of_nonneg_left (t.span e h).2.1 cost
  have rad : 0 < P.N^(-(3/100:ℝ)) := Real.rpow_pos_of_pos P.hN _
  unfold first recentBudget
  rw [← integral_inter_add_sdiff mw (first_int e t.h0 (Subset.refl _) (pin x))]
  apply add_le_add
  · refine (first_bound e t.h0 (measurableSet_Icc.inter mw) inter_subset_left
      (b:=2*P.N^(-(3/100:ℝ))) ?_).trans (mul_le_mul_of_nonneg_left coreB (by positivity))
    intro v hv
    rw [abs_sub_comm]
    refine (projected _ _ hv.1.1).trans ?_
    rw [abs_le]
    constructor <;> linarith [hv.2.1,hv.2.2,hx'.1,hx'.2]
  refine (first_bound e t.h0 (measurableSet_Icc.diff mw) sdiff_subset
    (b:=1) (fun _ hv => unit t hv.1 (valid_pin t hx))).trans ?_
  simpa only [one_mul] using tail

end
end CoulombR3.Section3.PinMoment
