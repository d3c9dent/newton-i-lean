import CoulombR3.Section3.RetainLow
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

/-- Residence time at positive times, with the actual lower speed scale
instead of the universal floor. -/
def Shell (P : GroupSystem n) (C : ℝ) :=
  ∀ i j, i ≠ j → ∀ Q, 0 < Q → Q ≤ 1 → ∀ p, 0 < p →
    volume {t ∈ Icc 0 P.t₁ | Q/2 < P.qScale i j t ∧ P.qScale i j t ≤ Q ∧
      P.r i j t ≤ p} ≤ ENNReal.ofReal (C * p / Q)

lemma band (pq : 0 < q) (lo : q ≤ Q) (hi : Q ≤ 1) :
    ∃ m : ℕ, let u := min 1 (q*2^m); u/2 < Q ∧ Q ≤ u ∧ q*2^m ≤ 2*u := by
  have g : ∃ m : ℕ, Q ≤ q*2^m := by
    obtain ⟨m,h⟩ := pow_unbounded_of_one_lt (Q/q) (by norm_num : (1:ℝ)<2)
    exact ⟨_, (div_le_iff₀' pq).mp h.le⟩
  have w := Nat.find_spec g
  have l : q*2^(Nat.find g) < 2*Q := by
    by_cases h : Nat.find g = 0
    · rw [h,pow_zero];linarith
    have t := not_le.mp (Nat.find_min g (show Nat.find g - 1 < Nat.find g by omega))
    rw [←Nat.sub_add_cancel (by omega : 1 ≤ Nat.find g), pow_succ, ←mul_assoc]
    linarith
  exact ⟨_,by dsimp only; exact ⟨by linarith [min_le_right (1:ℝ) (q*2^(Nat.find g))],
    le_min hi w,by linarith [le_min hi w]⟩⟩

lemma geometric {f : ℕ → Set ℝ} {S : Set ℝ} (hc : 0 ≤ C)
    (s : S ⊆ ⋃ n, f n)
    (c : ∀ n, volume (f n) ≤ ENNReal.ofReal (C * ((2:ℝ)⁻¹)^n)) :
    volume S ≤ ENNReal.ofReal (2*C) := by
  refine (measure_mono s).trans ((measure_iUnion_le f).trans
    ((tsum_le_tsum (f:=fun n => volume (f n)) c).trans_eq ?_))
  simp_rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),show ENNReal.ofReal 2 = 2 by norm_num]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv,
    mul_comm,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma positive_time (h : Shell P C) (hc : 0 < C) (pn : i ≠ j)
    (pq : 0 < q) (lo : ∀ t ∈ Icc 0 P.t₁, q ≤ P.qScale i j t)
    (p : ℝ) (hp : 0 < p) :
    volume {t ∈ Icc 0 P.t₁ | P.r i j t ≤ p} ≤ ENNReal.ofReal (4*C*p/q) := by
  let u := fun m : ℕ => min 1 (q*2^m)
  let f := fun m => {t ∈ Icc 0 P.t₁ | u m / 2 < P.qScale i j t ∧ P.qScale i j t ≤ u m ∧
    P.r i j t ≤ p ∧ q*2^m ≤ 2*u m}
  rw [show 4*C*p/q = 2*(2*C*p/q) by ring]
  refine geometric (f:=f) (by positivity) ?_ ?_
  · rintro t ⟨g,v⟩
    obtain ⟨n,a,b,l⟩ := band pq (lo t g) (min_le_left ..)
    exact mem_iUnion.mpr ⟨n,g,a,b,v,l⟩
  intro m
  by_cases w : q*2^m ≤ 2*u m
  · have a : 0 < u m := lt_min one_pos (by positivity)
    refine (measure_mono ?_).trans ((h i j pn _ a (min_le_left ..) p hp).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · exact fun t ht => ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1⟩
    rw [inv_pow, ←div_eq_mul_inv,div_div,div_le_div_iff₀ a (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ C*p by positivity)]
  · have e : f m = ∅ := Set.eq_empty_of_forall_notMem (fun _ l => w l.2.2.2.2)
    rw [e,measure_empty];exact bot_le

end Residence

end
end CoulombR3.Section3.TwoChords
