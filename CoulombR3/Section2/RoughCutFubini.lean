import CoulombR3.Section2.RoughActualDensity
import CoulombR3.Section2.RoughTreeVolume

/-! Conditional change of variables for a deepest cut with upstream
pins and phases left as parameters. -/

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- Integrate over a cut coordinate while all the upstream coordinates
remain visible in both the event and the transformed measure. -/
theorem roughCut_conditional_map {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (target : Measure Z)
    [SFinite μ] [SFinite ν] [SFinite target]
    (F : X × Y → Z) (hF : Measurable F)
    (hbound : ∀ y, Measure.map (fun x => F (x,y)) μ ≤ target) :
    Measure.map (fun p : X × Y => (F p, p.2)) (μ.prod ν) ≤ target.prod ν := by
  refine Measure.le_iff.mpr fun E hE => ?_
  have hmap : Measurable (fun p : X × Y => (F p, p.2)) := hF.prodMk measurable_snd
  rw [Measure.map_apply hmap hE, Measure.prod_apply_symm (hmap hE), Measure.prod_apply_symm hE]
  apply lintegral_mono
  intro y
  let s : Set Z := (fun z => (z,y)) ⁻¹' E
  have hs : MeasurableSet s := (measurable_id.prodMk measurable_const) hE
  have hm : Measurable (fun x => F (x,y)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have h := Measure.le_iff'.mp (hbound y) s
  rwa [Measure.map_apply hm hs] at h

/-- A product version keeping the good-event weight, so that the
remaining hit conditions may still involve the transformed coordinate. -/
theorem roughCut_conditional_goodMap {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (target : Measure Z)
    [SFinite μ] [SFinite ν] [SFinite target]
    {S : Set (X × Y)} (hS : MeasurableSet S)
    (F : X × Y → Z) (hF : Measurable F)
    (hbound : ∀ y, Measure.map (fun x => F (x,y))
      (μ.restrict ((fun x => (x,y)) ⁻¹' S)) ≤ target) :
    Measure.map (fun p : X × Y => (F p, p.2)) ((μ.prod ν).restrict S) ≤ target.prod ν := by
  refine Measure.le_iff.mpr fun E hE => ?_
  have hmap : Measurable (fun p : X × Y => (F p, p.2)) := hF.prodMk measurable_snd
  rw [Measure.map_apply hmap hE, Measure.restrict_apply (hmap hE),
    Measure.prod_apply_symm ((hmap hE).inter hS), Measure.prod_apply_symm hE]
  apply lintegral_mono
  intro y
  let s : Set Z := (fun z => (z,y)) ⁻¹' E
  have hs : MeasurableSet s := (measurable_id.prodMk measurable_const) hE
  have hm : Measurable (fun x => F (x,y)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have h := Measure.le_iff'.mp (hbound y) s
  rwa [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)] at h

/-- Conditional version of the actual cut estimate. In particular the
upstream coordinates are kept in the target of the change of variables. -/
theorem rough_actual_good_cut_fiber {Y : Type*} [MeasurableSpace Y]
    {B : RoughSpatialField} {a b : ℝ} (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    (μ : Measure PhasePoint) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (C : Y → RoughActualCut B a b) (t : Y → ℝ) (ht : ∀ y, t y ∈ Icc a b)
    {δ A R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hμ : μ ≤ volume.withDensity (fun x => ENNReal.ofReal (A * ‖x.1‖⁻¹ * ‖x.2‖⁻¹)))
    {S : Set (PhasePoint × Y)} (hS : MeasurableSet S)
    (hF : Measurable (fun p : PhasePoint × Y => (C p.2).cut (ht p.2) p.1))
    (hvel : ∀ (w : PhasePoint) y, (w,y) ∈ S → δ ≤ ‖w.1‖ ∧ δ ≤ ‖w.2‖ ∧ ‖w.1‖ ≤ R)
    (hExp : ∀ (w : PhasePoint) y, (w,y) ∈ S → ∀ v,
      δ * ‖v‖ ≤ ‖fderiv ℝ (fun u => ((C y).parent u (t y)).1) w.1 v‖) :
    let G := Real.exp (max 1 B.lip * (b - a))
    let L := B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a)) * (G ^ 2 + G)
    Measure.map (fun p : PhasePoint × Y => ((C p.2).cut (ht p.2) p.1, p.2))
      ((μ.prod ν).restrict S) ≤
      (ENNReal.ofReal ((12 * R * (1 + L) + 1) ^ 3 * A * (δ ^ 8)⁻¹) • volume).prod ν := by
  dsimp only
  refine roughCut_conditional_goodMap μ ν _ hS _ hF (fun y => ?_)
  let fiber := (fun w : PhasePoint => (w,y)) ⁻¹' S
  have hs : MeasurableSet fiber := (measurable_id.prodMk measurable_const) hS
  have h := (C y).cut_good_density_bounded (ht y) h0 hSym hδ hδ1 hA hR hs
    (fun w hw => hvel w y hw) (fun w hw => hExp w y hw)
  rw [← restrict_withDensity hs] at h
  exact (Measure.map_mono (Measure.restrict_mono le_rfl hμ)
    ((C y).cut_measurable (ht y) h0)).trans h

/-- Iteration of the conditional comparison, with one reference measure
for each stage of a fixed deepest-first cut order. -/
theorem roughCut_ordered_domination {X : Type*} [MeasurableSpace X] (n : ℕ)
    (F : ℕ → X → X) (S : ℕ → Set X) (reference : ℕ → Measure X)
    (hF : ∀ i < n, Measurable (F i))
    (hstep : ∀ i < n, Measure.map (F i) ((reference i).restrict (S i)) ≤ reference (i + 1))
    (law : ℕ → Measure X) (hstart : law 0 ≤ reference 0)
    (hlaw : ∀ i < n, law (i + 1) = Measure.map (F i) ((law i).restrict (S i))) :
    law n ≤ reference n := by
  have h (i : ℕ) (hi : i ≤ n) : law i ≤ reference i := by
    induction i with
    | zero => exact hstart
    | succ i ih =>
      have hi' : i < n := Nat.lt_of_succ_le hi
      rw [hlaw i hi']
      exact (Measure.map_mono (Measure.restrict_mono le_rfl (ih hi'.le)) (hF i hi')).trans
        (hstep i hi')
  exact h n le_rfl

end CoulombR3.Section2
