import CoulombR3.Section2.JetClosed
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
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  {C T : ℝ} {f : ℝ → X → Y} {d : ℝ → X → X →L[ℝ] Y}

theorem jointD (hc : 1 ≤ C)
    (hd : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (f t) (d t x) x)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖d t x‖ ≤ C)
    (hl : ∀ t ∈ Icc 0 T, ∀ x y, ‖d t x-d t y‖ ≤ C*‖x-y‖)
    (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry d) (Icc 0 T ×ˢ univ) := by
  intro p hp
  have ht (x : X) : Tendsto (fun t => f t x) (𝓝[Icc 0 T] p.1) (𝓝 (f p.1 x)) :=
    (hf.comp (continuousOn_id.prodMk (continuousOn_const (c := x)))
      (show MapsTo (fun t => (t,x)) (Icc 0 T) _ from fun _ h => ⟨h,trivial⟩)) p.1 hp.1
  haveI : (𝓝[Icc 0 T] p.1).NeBot := nhdsWithin_neBot_of_mem hp.1
  have u := (limitD hc (eventually_mem_nhdsWithin.mono hd)
    (eventually_mem_nhdsWithin.mono hb) (eventually_mem_nhdsWithin.mono hl) ht p.2).2
  rw [(hd p.1 hp.1 p.2).fderiv] at u
  have v : Tendsto Prod.fst (𝓝[Icc 0 T ×ˢ (univ : Set X)] p) (𝓝[Icc 0 T] p.1) :=
    continuousWithinAt_fst.tendsto_nhdsWithin (fun _ h => h.1)
  apply (u.comp v).congr_dist
  have hh : Tendsto (fun q : ℝ × X => C * ‖p.2-q.2‖) (𝓝[Icc 0 T ×ˢ univ] p) (𝓝 0) := by
    simpa using (show Continuous (fun q : ℝ × X => C * ‖p.2-q.2‖) by fun_prop).continuousWithinAt
      (s := Icc 0 T ×ˢ univ) (x := p) |>.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [dist_eq_norm]
  exact hl _ hq.1 _ _

theorem joints (h : ∀ t ∈ Icc 0 T, Good C (f t))
    (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) (ht : 0 ≤ T) :
    ContinuousOn (uncurry (fun t => fderiv ℝ (f t))) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (uncurry (fun t => fderiv ℝ (fderiv ℝ (f t)))) (Icc 0 T ×ˢ univ) := by
  unfold Good at h
  have hp := (h 0 ⟨le_rfl,ht⟩).pos
  have a := jointD hp (fun t he => (h t he).df) (fun t he => (h t he).bd)
    (fun t he => mean (h t he).dd (h t he).bb) hf
  exact ⟨a,jointD hp (fun t he => (h t he).dd) (fun t he => (h t he).bb)
    (fun t he => (h t he).lip) a⟩

theorem integrateD (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ))
    (hd : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (f t) (d t x) x)
    (hc : ContinuousOn (uncurry d) (Icc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖d t x‖ ≤ C)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (he : b ∈ Icc 0 T) (x : X) :
    HasFDerivAt (fun y => ∫ r in a..b, f r y) (∫ r in a..b, d r x) x := by
  have sub := uIcc_subset_Icc ha he
  have slice {E : Type} [NormedAddCommGroup E] {g : ℝ → X → E}
      (hg : ContinuousOn (uncurry g) (Icc 0 T ×ˢ univ)) (y : X) :
      ContinuousOn (fun t => g t y) [[a,b]] :=
    hg.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨sub hr,trivial⟩)
  have aux {s : Set ℝ} (hs : s ⊆ [[a,b]]) (hm : MeasurableSet s) :
      HasFDerivAt (fun y => ∫ r in s, f r y) (∫ r in s, d r x) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y t => f t y)
      (F' := fun y t => d t y) (bound := fun _ => C) univ_mem
      (Eventually.of_forall fun y => ((slice hf y).mono hs).aestronglyMeasurable hm)
      (((slice hf x).integrableOn_compact isCompact_uIcc).mono_set hs)
      (((slice hc x).mono hs).aestronglyMeasurable hm) ?_
      ((integrableOn_const isCompact_uIcc.measure_lt_top.ne).mono_set hs) ?_
    · exact (ae_restrict_mem hm).mono fun t ht y _ => hb _ (sub (hs ht)) y
    · exact (ae_restrict_mem hm).mono fun t ht y _ => hd _ (sub (hs ht)) y
  exact (aux (Ioc_subset_Icc_self.trans (Icc_subset_uIcc)) measurableSet_Ioc).sub
    (aux (Ioc_subset_Icc_self.trans (by rw [uIcc_comm]; exact Icc_subset_uIcc)) measurableSet_Ioc)
end Jet
end
end CoulombR3.Section2.Background.Picard
