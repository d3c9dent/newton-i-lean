import CoulombR3.Section2.PicardMild
import CoulombR3.Section2.PicardUnique
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box Asymptotics
variable {R L T : ℝ} {p : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}

theorem Mild.along (h : Mild p R L T f) {t : ℝ} (ht : t ∈ Icc 0 T)
    (z : PhasePoint) (s : ℝ) (hs : s ∈ Icc 0 T) :
    f s ((h.toBox.flow ht).atPhase z s) = f t z := by
  rw [h.fixed s hs,h.fixed t ht,update,update,h.toBox.back_eq hs,h.toBox.back_eq ht,
    (h.toBox.flow ht).restart (h.toBox.flow hs) ht hs (kp R L).le h.toBox.vi h.toBox.vlip z
      (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩)]

def transverse (v : PhasePoint) : (ℝ × PhasePoint) →L[ℝ] PhasePoint :=
  ContinuousLinearMap.snd ℝ ℝ PhasePoint -
    (ContinuousLinearMap.fst ℝ ℝ PhasePoint).smulRight v

theorem Mild.total (h : Mild p R L T f) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {d : ℝ → PhasePoint → PhasePoint →L[ℝ] ℝ}
    (hd : ∀ r ∈ Icc 0 T, ∀ x, HasFDerivAt (f r) (d r x) x)
    (hc : ContinuousOn (uncurry d) (Icc 0 T ×ˢ univ)) (z : PhasePoint) :
    HasFDerivAt (uncurry f) ((d t z).comp (transverse (vector f t z))) (t,z) := by
  have hi := Ioo_subset_Icc_self ht
  let u := (h.toBox.flow hi).atPhase z
  have hu : u t = z := (h.toBox.flow hi).initial hi z
  have hv : HasDerivAt u (vector f t z) t := by
    have hv' : HasDerivAt u (vector f t (u t)) t := path_deriv h.toBox hi z ht
    rwa [hu] at hv'
  let A := fun q : ℝ × PhasePoint => q.2 - u q.1
  have ha : HasFDerivAt A (transverse (vector f t z)) (t,z) := by
    have hf := (ContinuousLinearMap.fst ℝ ℝ PhasePoint).hasFDerivAt (x := (t,z))
    have e := (ContinuousLinearMap.snd ℝ ℝ PhasePoint).hasFDerivAt (x := (t,z)) |>.sub
      (hv.hasFDerivAt.comp (t,z) hf)
    convert e using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro q
      simp [transverse]
  have az : A (t,z) = 0 := by simp [A,hu]
  have ho : A =O[𝓝 (t,z)] (fun q => q-(t,z)) := by
    simpa [az] using ha.isBigO_sub
  have hr : (fun q : ℝ × PhasePoint => f q.1 q.2 - f t z - d t z (A q)) =o[𝓝 (t,z)] A := by
    apply isLittleO_iff.mpr
    intro ε he
    have ht' : Icc 0 T ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc])
    have hj : ContinuousAt (uncurry d) (t,z) :=
      hc.continuousAt (prod_mem_nhds ht' univ_mem)
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hj ε he
    have hc' : ContinuousAt (fun q : ℝ × PhasePoint => u q.1) (t,z) :=
      hv.continuousAt.comp continuousAt_fst
    have he' : ∀ᶠ q : ℝ × PhasePoint in 𝓝 (t,z), u q.1 ∈ ball z δ :=
      hc'.eventually (by change ball z δ ∈ 𝓝 (u t); rw [hu]; exact ball_mem_nhds _ hδ)
    filter_upwards [he',ball_mem_nhds (t,z) hδ,continuousAt_fst.preimage_mem_nhds ht'] with q hu' hq hq'
    change q.1 ∈ Icc 0 T at hq'
    have hdist := mem_ball.mp hq
    rw [Prod.dist_eq,max_lt_iff] at hdist
    change ‖f q.1 q.2 - f t z - d t z (q.2-u q.1)‖ ≤ _
    rw [← h.along hi z q.1 hq']
    apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun y _ => (hd q.1 hq' y).hasFDerivWithinAt) _ (convex_ball z δ) hu' (mem_ball.mpr hdist.2)
    intro y hy
    have e := hδ' (x := (q.1,y)) (by rw [Prod.dist_eq]; exact max_lt hdist.1 (mem_ball.mp hy))
    rw [dist_eq_norm] at e
    exact e.le
  have hg := hasFDerivAt_iff_isLittleO.mp ((d t z).hasFDerivAt.comp (t,z) ha)
  apply hasFDerivAt_iff_isLittleO.mpr
  refine ((hr.trans_isBigO ho).add hg).congr_left ?_
  intro q
  simp only [comp_apply,az,map_zero,sub_zero,uncurry]
  abel
end Picard
end
end CoulombR3.Section2.Background
