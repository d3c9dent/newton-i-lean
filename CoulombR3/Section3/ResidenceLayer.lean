import CoulombR3.Section3.ResidencePast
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
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

def Small (J : Set ℝ) (X Y : ℝ → PhasePoint) (p : ℝ) :=
  {t ∈ J | difference X Y t ≤ p}

lemma kernel (hb : 0 < b) (hw : 0 < W) (hd : 0 < δ) (cl : IsClosed J)
    (cx : ContinuousOn X J) (cy : ContinuousOn Y J)
    (close : ∀ p, δ ≤ p → volume (Small J X Y p) ≤ ENNReal.ofReal (W*p)) :
    peak J b δ X Y ≤ ENNReal.ofReal (4*W/b) := by
  let c (n : ℕ) := (2:ℝ)^n*δ
  have pc (n) : 0 < c n := by unfold c; positivity
  let A (n : ℕ) := Small J X Y (2*c n)
  let f (n : ℕ) := (A n).indicator (fun _ => ENNReal.ofReal ((c n ^ 2)⁻¹))
  have ma (n : ℕ) : MeasurableSet (A n) :=
    (cl.isClosed_le (cx.fst.sub cy.fst).norm continuousOn_const).measurableSet
  have mf (n : ℕ) : Measurable (f n) := measurable_const.indicator (ma n)
  have bnd (n : ℕ) :
      (∫⁻ t, f n t) ≤ ENNReal.ofReal (2*W/δ) * ((2:ℝ≥0∞)⁻¹)^n := by
    have l : δ ≤ c n := le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num))
    have w : δ ≤ 2*c n := by linarith
    have h := pc n
    rw [show ((2:ℝ≥0∞)⁻¹)^n = ENNReal.ofReal (((2:ℝ)⁻¹)^n) by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num]
    unfold f
    rw [lintegral_indicator_const (ma _)]
    refine (mul_le_mul' le_rfl (close _ w)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [inv_pow]
    unfold c
    field_simp
  unfold peak BTest
  rw [←lintegral_indicator cl.measurableSet]
  have dom : J.indicator (BIntegrand δ (fun t => (X t).1) (fun t => (Y t).1)) ≤
      fun t => ∑' n, f n t := by
    intro t
    by_cases m : t ∈ J
    · obtain ⟨n,lo,hi⟩ := exists_nat_pow_near
        ((one_le_div hd).mpr (le_add_of_nonneg_right (differ_nn X Y t))) (by norm_num : (1:ℝ)<2)
      rw [le_div_iff₀ hd] at lo
      rw [div_lt_iff₀ hd,pow_succ] at hi
      have a : t ∈ A n := ⟨m,by unfold c; linarith⟩
      refine le_trans ?_ (le_tsum (fun n => f n t) n)
      rw [indicator_of_mem m]
      unfold f
      rw [indicator_of_mem a]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos (pc _) _) (pow_le_pow_left₀ (pc _).le lo 2))
    rw [indicator_of_notMem m]
    exact bot_le
  refine (mul_le_mul' le_rfl (lintegral_mono dom)).trans ?_
  rw [lintegral_tsum (fun n => (mf n).aemeasurable)]
  refine (mul_le_mul' le_rfl (tsum_le_tsum bnd)).trans_eq ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv,
    ←show ENNReal.ofReal 2 = 2 by norm_num,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

end Residence

end
end CoulombR3.Section3.TwoChords
