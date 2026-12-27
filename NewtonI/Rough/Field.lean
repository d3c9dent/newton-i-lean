import NewtonI.Rough.SO3

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

variable {N x a b c d y z w p q k T R K P C D : ℝ} {i j l : ℕ}
variable (data : RoughFieldData a T)
include data in
lemma start : 0 ∈ Icc (-a) T := ⟨neg_nonpos.mpr data.ha.le,data.ha.le.trans data.haT⟩
lemma symmetric (t : ℝ) (_ : t ∈ Icc (-a) T) (x u w : R3) :
    ⟪data.field.spatial t x u,w⟫ = ⟪u,data.field.spatial t x w⟫ := by
  by_cases ht : t ∈ Icc 0 T
  · simpa [RoughFieldData.field,RoughFieldData.extend,ht] using data.sym t ht x u w
  · simp [RoughFieldData.field,RoughFieldData.extend,ht]

def Fits (N : ℝ) := Room N (cap N) data.field (-a) T ∧
  (rough_actual_bad_time_fiber (start data) (symmetric data)).choose ≤ cap N

lemma fits : ∀ᶠ N : ℝ in atTop, Fits data N :=
  (room_eventual data.field (-a) T).and (cap_grows.eventually (eventually_ge_atTop _))

lemma phase_box (h : Fits data N) (hc : 0 < C) (c : C ≤ cap N) :
    (volume (Metric.closedBall (0:PhasePoint) C)).toReal ≤ cap N^30 := by
  have eq : Metric.closedBall (0:PhasePoint) C =
      Metric.closedBall (0:R3) C ×ˢ Metric.closedBall (0:R3) C := by
    ext z
    simp [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  have u := h.1.toLarge
  have v := ((u.unit hc.le c).pow 3).mul (u.unit unitBallVolumeR3_nonneg h.1.ball)
  rw [eq,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul]
  have f := volume_real_closedBall_R3 (0:R3) hc.le
  rw [Measure.real] at f
  rw [f]
  exact ((v.mul v).up (by decide : 4+4 ≤ 30)).bound

end
end NewtonI.Rough
