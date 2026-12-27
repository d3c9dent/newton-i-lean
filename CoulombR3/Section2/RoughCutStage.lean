import CoulombR3.Section2.RoughCutSequence

/-! A conditional cut replaces one factor of the reference product. -/

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- If a restricted coordinate map has a uniform pushforward bound,
the law after replacing that coordinate is dominated by the product
with that factor replaced. The other coordinates retain their
reference measures. -/
theorem rough_cut_replace_factor {X : Type*} [MeasurableSpace X] {n : ℕ}
    (ref : Fin (n + 1) → Measure X) (ρ : Measure X)
    [∀ i, SigmaFinite (ref i)] [SigmaFinite ρ]
    (i : Fin (n + 1)) {S : Set (X × (Fin n → X))} (hS : MeasurableSet S)
    (F : X × (Fin n → X) → X) (hF : Measurable F)
    (hbound : ∀ y, Measure.map (fun x => F (x,y))
      ((ref i).restrict ((fun x => (x,y)) ⁻¹' S)) ≤ ρ)
    (μ : Measure (Fin (n + 1) → X)) (hμ : μ ≤ Measure.pi ref) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i
    Measure.map (fun x => e.symm (F (e x), (e x).2)) (μ.restrict (e ⁻¹' S)) ≤
      Measure.pi (Function.update ref i ρ) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i
  let tail := Measure.pi fun j => ref (i.succAbove j)
  let mapCut := fun p : X × (Fin n → X) => (F p,p.2)
  have hm : Measurable mapCut := hF.prodMk measurable_snd
  have he := measurePreserving_piFinSuccAbove ref i
  have hmap : Measure.map e (μ.restrict (e ⁻¹' S)) ≤ ((ref i).prod tail).restrict S := by
    have hh : Measure.map e (μ.restrict (e ⁻¹' S)) = (Measure.map e μ).restrict S := by
      ext E hE
      rw [Measure.map_apply e.measurable hE, Measure.restrict_apply (e.measurable hE),
        Measure.restrict_apply hE, Measure.map_apply e.measurable (hE.inter hS), preimage_inter]
    rw [hh, ← he.map_eq]
    exact Measure.restrict_mono le_rfl (Measure.map_mono hμ e.measurable)
  have hcut : Measure.map mapCut (((ref i).prod tail).restrict S) ≤ ρ.prod tail :=
    roughCut_conditional_goodMap (ref i) tail ρ hS F hF hbound
  have hafter : ∀ j, SigmaFinite (Function.update ref i ρ j) := fun j => by
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using (inferInstance : SigmaFinite ρ)
    · simpa only [Function.update_of_ne h] using (inferInstance : SigmaFinite (ref j))
  letI := hafter
  have he' := measurePreserving_piFinSuccAbove (Function.update ref i ρ) i
  have ht : (fun j : Fin n => Function.update ref i ρ (i.succAbove j)) = fun j => ref (i.succAbove j) := by
    funext j
    exact Function.update_of_ne (i.succAbove_ne j) ρ ref
  have hback : Measure.map e.symm (ρ.prod tail) = Measure.pi (Function.update ref i ρ) := by
    have h := (he'.symm e).map_eq
    simpa only [Function.update_self, ht, tail] using h
  change Measure.map (e.symm ∘ mapCut ∘ e) (μ.restrict (e ⁻¹' S)) ≤ _
  rw [← Measure.map_map e.symm.measurable (hm.comp e.measurable), ← Measure.map_map hm e.measurable,
    ← hback]
  exact Measure.map_mono ((Measure.map_mono hmap hm).trans hcut) e.symm.measurable

/-- A bound can be restricted to the retained range of a cut. -/
theorem roughCut_map_restrict_range {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} {f : X → Z} (hf : Measurable f)
    {S : Set X} {T : Set Z} (hT : MeasurableSet T)
    (hs : MapsTo f S T) (h : Measure.map f (μ.restrict S) ≤ ν) :
    Measure.map f (μ.restrict S) ≤ ν.restrict T := by
  have hnull : (Measure.map f (μ.restrict S)) Tᶜ = 0 := by
    rw [Measure.map_apply hf hT.compl, Measure.restrict_apply (hf hT.compl)]
    have he : f ⁻¹' Tᶜ ∩ S = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ hx => hx.1 (hs hx.2))
    rw [he, measure_empty]
  have hae : ∀ᵐ z ∂Measure.map f (μ.restrict S), z ∈ T := by
    rwa [ae_iff]
  have he := Measure.restrict_eq_self_of_ae_mem hae
  rw [← he]
  exact Measure.restrict_mono_measure h T

/-- A good cut uses the original velocity law and introduces one
bounded root-phase factor in the reference product. Its metadata stays
in its original product measure. -/
theorem rough_actual_good_factor {Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {B : RoughSpatialField} {a b : ℝ} (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    (ref : Fin (n + 1) → Measure (PhasePoint × Y)) [∀ i, SigmaFinite (ref i)]
    (i : Fin (n + 1)) (μv : Measure PhasePoint) (τ : Measure Y) [SFinite μv] [SigmaFinite τ]
    (href : ref i ≤ μv.prod τ) {R A δ : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hμv : μv ≤ volume.withDensity (fun x => ENNReal.ofReal (A * ‖x.1‖⁻¹ * ‖x.2‖⁻¹)))
    (C : (Fin n → PhasePoint × Y) → Y → RoughActualCut B a b)
    (t : (Fin n → PhasePoint × Y) → Y → ℝ) (ht : ∀ z y, t z y ∈ Icc a b)
    {S : Set ((PhasePoint × Y) × (Fin n → PhasePoint × Y))} (hS : MeasurableSet S)
    (hF : Measurable (fun p : (PhasePoint × Y) × (Fin n → PhasePoint × Y) =>
      (C p.2 p.1.2).cut (ht p.2 p.1.2) p.1.1))
    (hvel : ∀ (w : PhasePoint) y z, ((w,y),z) ∈ S → δ ≤ ‖w.1‖ ∧ δ ≤ ‖w.2‖ ∧ ‖w.1‖ ≤ R)
    (hExp : ∀ (w : PhasePoint) y z, ((w,y),z) ∈ S → ∀ v,
      δ * ‖v‖ ≤ ‖fderiv ℝ (fun u => ((C z y).parent u (t z y)).1) w.1 v‖)
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤)
    (hQ' : ∀ (w : PhasePoint) y z, ((w,y),z) ∈ S → (C z y).cut (ht z y) w ∈ Q)
    (μ : Measure (Fin (n + 1) → PhasePoint × Y)) (hμ : μ ≤ Measure.pi ref) :
    let G := Real.exp (max 1 B.lip * (b - a))
    let L := B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a)) * (G ^ 2 + G)
    let ρ := (ENNReal.ofReal ((12 * R * (1 + L) + 1) ^ 3 * A * (δ ^ 8)⁻¹) •
      ((volume : Measure PhasePoint).restrict Q)).prod τ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => PhasePoint × Y) i
    let F (p : (PhasePoint × Y) × (Fin n → PhasePoint × Y)) :=
      ((C p.2 p.1.2).cut (ht p.2 p.1.2) p.1.1, p.1.2)
    Measure.map (fun x => e.symm (F (e x), (e x).2)) (μ.restrict (e ⁻¹' S)) ≤
      Measure.pi (Function.update ref i ρ) := by
  let G := Real.exp (max 1 B.lip * (b - a))
  let L := B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a)) * (G ^ 2 + G)
  let D := ENNReal.ofReal ((12 * R * (1 + L) + 1) ^ 3 * A * (δ ^ 8)⁻¹)
  let F (p : (PhasePoint × Y) × (Fin n → PhasePoint × Y)) :=
    ((C p.2 p.1.2).cut (ht p.2 p.1.2) p.1.1, p.1.2)
  have hFm : Measurable F := hF.prodMk measurable_fst.snd
  let : IsFiniteMeasure ((volume : Measure PhasePoint).restrict Q) := ⟨by simpa using hQfin⟩
  let : IsFiniteMeasure (D • ((volume : Measure PhasePoint).restrict Q)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine rough_cut_replace_factor ref ((D • ((volume : Measure PhasePoint).restrict Q)).prod τ)
    i hS F hFm (fun z => ?_) μ hμ
  let S' := (fun x : PhasePoint × Y => (x,z)) ⁻¹' S
  have hS' : MeasurableSet S' := (measurable_id.prodMk measurable_const) hS
  have hm : Measurable (fun x => F (x,z)) :=
    hFm.comp (measurable_id.prodMk measurable_const)
  have hm' : Measurable (fun x : PhasePoint × Y => (C z x.2).cut (ht z x.2) x.1) := hm.fst
  have hloc := rough_actual_good_cut_fiber h0 hSym μv τ (C z) (t z) (ht z) hδ hδ1 hA hR hμv
    hS' hm' (fun w y hw => hvel w y z hw) (fun w y hw => hExp w y z hw)
  have hh := (Measure.map_mono (Measure.restrict_mono le_rfl href) hm).trans hloc
  have hloc' := roughCut_map_restrict_range hm
    (hQ.prod MeasurableSet.univ) (fun x hx => ⟨hQ' x.1 x.2 z hx, mem_univ _⟩) hh
  rwa [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_smul] at hloc'

/-- Once every designated root has been introduced, all pin metadata
can be frozen simultaneously. Conditional root-volume bounds integrate
against the full metadata product without a loss in the hit scale. -/
theorem rough_cut_final_root_fibers {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]
    (rootLaw : ι → Measure PhasePoint) (metaLaw : ι → Measure Y)
    [∀ i, SigmaFinite (rootLaw i)] [∀ i, SigmaFinite (metaLaw i)]
    (μ : Measure (ι → PhasePoint × Y)) (hμ : μ ≤ Measure.pi fun i => (rootLaw i).prod (metaLaw i))
    {E : Set ((ι → PhasePoint) × (ι → Y))} (hE : MeasurableSet E)
    {cost : ℝ≥0∞}
    (hfiber : ∀ y, Measure.pi rootLaw {x | (x,y) ∈ E} ≤ cost) :
    μ ((MeasurableEquiv.arrowProdEquivProdArrow PhasePoint Y ι) ⁻¹' E) ≤
      cost * ∏ i, metaLaw i univ := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow PhasePoint Y ι
  have h := measurePreserving_arrowProdEquivProdArrow PhasePoint Y ι rootLaw metaLaw
  refine (Measure.le_iff'.mp hμ _).trans ?_
  change Measure.pi (fun i => (rootLaw i).prod (metaLaw i)) (e ⁻¹' E) ≤ _
  rw [← Measure.map_apply e.measurable hE, h.map_eq, Measure.prod_apply_symm hE]
  exact (lintegral_mono hfiber).trans_eq (by rw [lintegral_const, Measure.pi_univ])

end CoulombR3.Section2
