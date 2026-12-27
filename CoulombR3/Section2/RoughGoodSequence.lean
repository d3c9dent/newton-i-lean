import CoulombR3.Section2.RoughGoodCutData

/-! The measurable law of a sequence of good cuts. -/

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

abbrev RoughArrayState (n : ℕ) (Rest : Type*) :=
  (Fin (n + 1) → RoughCutCell) × Rest

namespace RoughGoodCutData

variable {n : ℕ} {Rest : Type*} [MeasurableSpace Rest] {a b : ℝ}
variable (B : RoughSpatialField)
variable (D : Fin (n + 1) → RoughGoodCutData a b
  (RoughPinParameters × (Fin n → RoughCutCell) × Rest))

def split (i : Fin (n + 1)) (p : RoughArrayState n Rest) :
    PhasePoint × (RoughPinParameters × (Fin n → RoughCutCell) × Rest) :=
  ((p.1 i).1, (p.1 i).2, (fun j => p.1 (i.succAbove j)), p.2)

theorem measurable_split (i : Fin (n + 1)) :
    Measurable (split (Rest := Rest) i) := by
  have hp (j : Fin (n + 1)) := (measurable_pi_apply j).comp
    (measurable_fst : Measurable (Prod.fst : RoughArrayState n Rest → _))
  exact (hp i).fst.prodMk ((hp i).snd.prodMk
    ((Measurable.of_eval (fun j : Fin n => hp (i.succAbove j))).prodMk measurable_snd))

noncomputable def replace (i : Fin (n + 1)) (p : RoughArrayState n Rest) : RoughArrayState n Rest :=
  (Function.update p.1 i ((D i).image B (split i p), (p.1 i).2), p.2)

theorem measurable_replace (h0 : 0 ∈ Icc a b) (i : Fin (n + 1)) :
    Measurable (replace B D i) := by
  have hp := (measurable_pi_apply i).comp
    (measurable_fst : Measurable (Prod.fst : RoughArrayState n Rest → _))
  have hi := ((D i).measurable_image B h0).comp (measurable_split (Rest := Rest) i)
  exact (measurable_update'.comp (measurable_fst.prodMk (hi.prodMk hp.snd))).prodMk measurable_snd

noncomputable def retained (R δ : ℝ) (Q : Set PhasePoint) (i : Fin (n + 1)) :
    Set (RoughArrayState n Rest) :=
  split i ⁻¹' (D i).good B R δ Q

theorem measurableSet_retained (h0 : 0 ∈ Icc a b) (R δ : ℝ) {Q : Set PhasePoint}
    (hQ : MeasurableSet Q) (i : Fin (n + 1)) :
    MeasurableSet (retained B D R δ Q i) :=
  measurable_split i ((D i).good_measurable B h0 R δ hQ)

end RoughGoodCutData

private theorem rough_map_prod_restrict_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ρ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ρ] [SFinite ν]
    {S : Set (X × Y)} (hS : MeasurableSet S) (F : X × Y → X) (hF : Measurable F)
    (h : ∀ y, Measure.map (fun x => F (x,y))
      (μ.restrict ((fun x => (x,y)) ⁻¹' S)) ≤ ρ)
    (law : Measure (X × Y)) (hlaw : law ≤ μ.prod ν) :
    Measure.map (fun p => (F p,p.2)) (law.restrict S) ≤ ρ.prod ν :=
  (Measure.map_mono (Measure.restrict_mono le_rfl hlaw) (hF.prodMk measurable_snd)).trans
    (roughCut_conditional_goodMap μ ν ρ hS F hF h)

namespace RoughGoodCutData

variable {n : ℕ} {Rest : Type*} [MeasurableSpace Rest] {a b : ℝ}
variable (B : RoughSpatialField)
variable (D : Fin (n + 1) → RoughGoodCutData a b
  (RoughPinParameters × (Fin n → RoughCutCell) × Rest))

set_option maxHeartbeats 3500000 in

/-- Conditioning on all the remaining pins still leaves the selected
velocity factor dominated by its original reference law. -/
theorem replace_domination (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    (ref : Fin (n + 1) → Measure RoughCutCell) [∀ i, SigmaFinite (ref i)]
    (i : Fin (n + 1)) (μv : Measure PhasePoint) (τ : Measure RoughPinParameters)
    [SFinite μv] [SigmaFinite τ] (href : ref i ≤ μv.prod τ)
    {R A δ : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hμv : μv ≤ volume.withDensity (fun x => ENNReal.ofReal (A * ‖x.1‖⁻¹ * ‖x.2‖⁻¹)))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤)
    (ν : Measure Rest) [SigmaFinite ν] (law : Measure (RoughArrayState n Rest))
    (hlaw : law ≤ (Measure.pi ref).prod ν) :
    let G := Real.exp (max 1 B.lip * (b - a))
    let L := B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a)) * (G ^ 2 + G)
    let ρ := (ENNReal.ofReal ((12 * R * (1 + L) + 1) ^ 3 * A * (δ ^ 8)⁻¹) •
      ((volume : Measure PhasePoint).restrict Q)).prod τ
    Measure.map (replace B D i) (law.restrict (retained B D R δ Q i)) ≤
      (Measure.pi (Function.update ref i ρ)).prod ν := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => RoughCutCell) i
  have hm := measurable_replace B D h0 i
  let G := Real.exp (max 1 B.lip * (b - a))
  let L := B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a)) * (G ^ 2 + G)
  let d := ENNReal.ofReal ((12 * R * (1 + L) + 1) ^ 3 * A * (δ ^ 8)⁻¹)
  let ρ : Measure RoughCutCell := (d • ((volume : Measure PhasePoint).restrict Q)).prod τ
  let : IsFiniteMeasure ((volume : Measure PhasePoint).restrict Q) := ⟨by simpa using hQfin⟩
  let : IsFiniteMeasure (d • ((volume : Measure PhasePoint).restrict Q)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  let : ∀ j, SigmaFinite (Function.update ref i ρ j) := fun j => by
    by_cases he : j = i
    · subst j; simp only [Function.update_self]; dsimp [ρ]; infer_instance
    · rw [Function.update_of_ne he]; infer_instance
  refine rough_map_prod_restrict_bound (Measure.pi ref) (Measure.pi (Function.update ref i ρ)) ν
    (measurableSet_retained B D h0 R δ hQ i) _ hm.fst ?_ law hlaw
  intro y
  let C (z : Fin n → RoughCutCell) (m : RoughPinParameters) := (D i).actual B (m,z,y)
  let t (z : Fin n → RoughCutCell) (m : RoughPinParameters) := ((D i).t₂ (m,z,y) : ℝ)
  let S : Set (RoughCutCell × (Fin n → RoughCutCell)) :=
    {p | (p.1.1,p.1.2,p.2,y) ∈ (D i).good B R δ Q}
  have harg : Measurable (fun p : RoughCutCell × (Fin n → RoughCutCell) =>
      (p.1.1,p.1.2,p.2,y)) := measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_const))
  have hs : MeasurableSet S := by
    change MeasurableSet ((fun p : RoughCutCell × (Fin n → RoughCutCell) =>
      (p.1.1,p.1.2,p.2,y)) ⁻¹' (D i).good B R δ Q)
    exact (D i).good_measurable B h0 R δ hQ |>.preimage harg
  have hF : Measurable (fun p : RoughCutCell × (Fin n → RoughCutCell) =>
      (C p.2 p.1.2).cut ((D i).t₂ (p.1.2,p.2,y)).property p.1.1) := by
    change Measurable (fun p : RoughCutCell × (Fin n → RoughCutCell) =>
      (D i).image B (p.1.1,p.1.2,p.2,y))
    exact ((D i).measurable_image B h0).comp harg
  have hvel (w : PhasePoint) m z (hp : ((w,m),z) ∈ S) :
      δ ≤ ‖w.1‖ ∧ δ ≤ ‖w.2‖ ∧ ‖w.1‖ ≤ R := ⟨hp.1,hp.2.1,hp.2.2.1⟩
  have hExp (w : PhasePoint) m z (hp : ((w,m),z) ∈ S) (v : R3) :
      δ * ‖v‖ ≤ ‖fderiv ℝ (fun u => ((C z m).parent u (t z m)).1) w.1 v‖ :=
    (D i).good_expansion B R δ Q hp v
  have hc := rough_actual_good_factor h0 hSym ref i μv τ href hR hA hδ hδ1 hμv C t
    (fun z m => ((D i).t₂ (m,z,y)).property) hs hF hvel hExp hQ hQfin
    (fun w m z (hp : ((w,m),z) ∈ S) => hp.2.2.2.2) (Measure.pi ref) le_rfl
  have he (x : Fin (n + 1) → RoughCutCell) :
      e.symm (((D i).image B (split i (x,y)), (x i).2), (e x).2) =
        Function.update x i ((D i).image B (split i (x,y)), (x i).2) := by
    apply e.injective
    simp only [MeasurableEquiv.apply_symm_apply]
    apply Prod.ext
    · change ((D i).image B (split i (x,y)), (x i).2) =
        Function.update x i ((D i).image B (split i (x,y)), (x i).2) i
      rw [Function.update_self]
    · funext j
      change x (i.succAbove j) =
        Function.update x i ((D i).image B (split i (x,y)), (x i).2) (i.succAbove j)
      rw [Function.update_of_ne (i.succAbove_ne j)]
  have heq : (fun x : Fin (n + 1) → RoughCutCell => (replace B D i (x,y)).1) =
      (fun x => e.symm (((D i).image B (split i (x,y)), (x i).2), (e x).2)) :=
    funext fun x => (he x).symm
  change Measure.map (fun x : Fin (n + 1) → RoughCutCell => (replace B D i (x,y)).1)
    ((Measure.pi ref).restrict (e ⁻¹' S)) ≤ Measure.pi (Function.update ref i ρ)
  rw [heq]
  exact hc

end RoughGoodCutData
end CoulombR3.Section2
