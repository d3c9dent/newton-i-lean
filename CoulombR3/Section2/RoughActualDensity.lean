import CoulombR3.Section2.RoughCutMatrix
import CoulombR3.Section2.RoughCutCharts

/-! Density of the actual long-path cut on its uniform good set. -/

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

theorem RoughActualCut.cut_good_density_bounded
    {B : RoughSpatialField} {a b : ℝ} (C : RoughActualCut B a b) {t : ℝ}
    (ht : t ∈ Icc a b) (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    {δ A R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hR : 0 ≤ R)
    {S : Set PhasePoint} (hS : MeasurableSet S)
    (hvel : ∀ w ∈ S, δ ≤ ‖w.1‖ ∧ δ ≤ ‖w.2‖ ∧ ‖w.1‖ ≤ R)
    (hExp : ∀ w ∈ S, ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ (fun u => (C.parent u t).1) w.1 v‖) :
    let G := Real.exp (max 1 B.lip * (b - a))
    let L := B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a)) * (G ^ 2 + G)
    Measure.map (C.cut ht) ((volume.restrict S).withDensity
      (fun x => ENNReal.ofReal (A * ‖x.1‖⁻¹ * ‖x.2‖⁻¹))) ≤
      ENNReal.ofReal ((12 * R * (1 + L) + 1) ^ 3 * A * (δ ^ 8)⁻¹) • volume := by
  let G := Real.exp (max 1 B.lip * (b - a))
  let L := B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a)) * (G ^ 2 + G)
  have hL : 0 ≤ L := by
    dsimp [L, G]
    have hh := sub_nonneg.mpr (ht.1.trans ht.2)
    have hr := B.remainder_nonneg
    positivity
  obtain ⟨ρ, n, charts, hs, hm, hc, hdiam, hn⟩ := rough_good_cut_charts hR hL hδ hδ1
  let M := fderiv ℝ (fun u => (C.parent u t).1)
  let P := fderiv ℝ (fun u => (C.parent u t).2)
  have hDer (u : R3) : HasFDerivAt (fun u => (C.parent u t).1) (M u) u ∧
      HasFDerivAt (fun u => (C.parent u t).2) (P u) u := by
    obtain ⟨M', P', _, _, hD, _⟩ := C.parent_variational u
    obtain ⟨hm', hp'⟩ := hD t ht
    exact ⟨hm'.differentiableAt.hasFDerivAt, hp'.differentiableAt.hasFDerivAt⟩
  refine C.cut_good_density ht h0 hSym hδ hA hL hs hS charts hm (fun w hw => ?_)
    hdiam M P (fun x => (hDer x).1) (fun x => (hDer x).2)
    (fun w hw => rough_cut_det_of_expansion (M w.1) hδ.le (hExp w hw)) hExp
    (fun x y => C.parent_taylor ht x y (hDer x).1)
    (fun x hx => ⟨(hvel x hx).1, (hvel x hx).2.1⟩) hn
  apply hc
  simpa only [Metric.mem_closedBall, dist_zero_right] using (hvel w hw).2.2

end CoulombR3.Section2
