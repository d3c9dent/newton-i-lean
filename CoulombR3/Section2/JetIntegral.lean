import CoulombR3.Section2.JetJoint
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Jet
variable [FiniteDimensional ℝ X] {T C s : ℝ} {f : ℝ → X → X}

theorem jointValue (h : ∀ t ∈ Icc 0 T, Good C (f t))
    (hc : ∀ x, ContinuousOn (fun r => f r x) (Icc 0 T)) :
    ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) := by
  intro p hp
  have v : Tendsto Prod.fst (𝓝[Icc 0 T ×ˢ (univ : Set X)] p) (𝓝[Icc 0 T] p.1) :=
    continuousWithinAt_fst.tendsto_nhdsWithin (fun _ h => h.1)
  apply ((hc p.2 p.1 hp.1).tendsto.comp v).congr_dist
  have hh : Tendsto (fun q : ℝ × X => C * ‖p.2-q.2‖) (𝓝[Icc 0 T ×ˢ univ] p) (𝓝 0) := by
    simpa using (show Continuous (fun q : ℝ × X => C * ‖p.2-q.2‖) by fun_prop).continuousWithinAt
      (s := Icc 0 T ×ˢ univ) (x := p) |>.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [dist_eq_norm]
  unfold Good at h
  exact mean (h _ hq.1).df (h _ hq.1).bd _ _

theorem identity : Good 2 (fun x : X => x) := by
  apply good (d := fun _ => ContinuousLinearMap.id ℝ X) (b := fun _ => 0)
  exact ⟨by norm_num,fun x => hasFDerivAt_id x,fun x => hasFDerivAt_const _ _,
    fun _ => (ContinuousLinearMap.norm_id_le).trans (by norm_num),fun _ => (norm_zero (E := X →L[ℝ] X →L[ℝ] X)).le.trans (by norm_num),fun x y => by rw [sub_zero]; exact (norm_zero (E := X →L[ℝ] X →L[ℝ] X)).le.trans (by positivity)⟩

def primitive (f : ℝ → X → X) (s t : ℝ) (x : X) := x + ∫ u in s..t, f u x

theorem integrate (h : ∀ t ∈ Icc 0 T, Good C (f t)) (hs : s ∈ Icc 0 T)
    (hc : ∀ x, ContinuousOn (fun r => f r x) (Icc 0 T)) (hT : C*T ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Good 2 (primitive f s t) := by
  have hi := hs.1.trans hs.2
  have j := jointValue h hc
  obtain ⟨j1,j2⟩ := joints h j hi
  unfold Good at h
  let d := fun r => fderiv ℝ (f r)
  let b := fun r => fderiv ℝ (d r)
  have hd := integrateD j (fun r hr => (h r hr).df) j1 (fun r hr => (h r hr).bd) hs ht
  have hb := integrateD j1 (fun r hr => (h r hr).dd) j2 (fun r hr => (h r hr).bb) hs ht
  have hp := zero_le_one.trans (h s hs).pos
  have hw : C*|t-s| ≤ 1 :=
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩) hp).trans hT
  have sub := uIcc_subset_Icc hs ht
  have bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
      (hg : ∀ u ∈ Icc 0 T, ‖g u‖ ≤ C) : ‖∫ u in s..t, g u‖ ≤ 1 :=
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => hg u (sub (uIoc_subset_uIcc hu)))).trans hw
  apply good (d := fun x => ContinuousLinearMap.id ℝ X + ∫ r in s..t, d r x)
    (b := fun x => ∫ r in s..t, b r x)
  refine ⟨by norm_num,fun x => (hasFDerivAt_id x).add (hd x),fun x => (hb x).const_add _,?_,?_,?_⟩
  · intro x
    exact (norm_add_le ..).trans ((add_le_add ContinuousLinearMap.norm_id_le
      (bound fun u hu => (h u hu).bd x)).trans (by norm_num))
  · intro x
    exact (bound fun u hu => (h u hu).bb x).trans (by norm_num)
  intro x y
  have ib (z : X) : IntervalIntegrable (fun r => b r z) volume s t := by
    apply ContinuousOn.intervalIntegrable
    exact j2.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨sub hr,trivial⟩)
  rw [← intervalIntegral.integral_sub (ib x) (ib y)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r hr => (h r (sub (uIoc_subset_uIcc hr))).lip x y)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hw.trans (by norm_num)) (norm_nonneg _)
end Jet
end
end CoulombR3.Section2.Background.Picard
