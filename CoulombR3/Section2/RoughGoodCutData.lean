import CoulombR3.Section2.RoughCutArray

/-! Measurable good-cut states with the hard forcings frozen. -/

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- The variables left visible when the two ordinary velocities are
integrated. In particular, the parent phase at the first pin time
may depend on the other, unprocessed coordinates. -/
structure RoughGoodCutData (a b : ℝ) (Y : Type*) [MeasurableSpace Y] where
  t₁ : Y → Icc a b
  t₂ : Y → Icc a b
  bridge : Y → Icc a b
  upstream : Y → PhasePoint
  x₁ : Y → R3
  x₂ : Y → R3
  jump : Y → PhasePoint
  g₁ : ℝ → R3
  g₂ : ℝ → R3
  g₃ : ℝ → R3
  hg₁ : IntegrableOn g₁ (Icc a b)
  hg₂ : IntegrableOn g₂ (Icc a b)
  hg₃ : IntegrableOn g₃ (Icc a b)
  ht₁ : Measurable t₁
  ht₂ : Measurable t₂
  hbridge : Measurable bridge
  hupstream : Measurable upstream
  hx₁ : Measurable x₁
  hx₂ : Measurable x₂
  hjump : Measurable jump

namespace RoughGoodCutData
variable {a b : ℝ} {Y : Type*} [MeasurableSpace Y] (D : RoughGoodCutData a b Y)
variable (B : RoughSpatialField)

def actual (y : Y) : RoughActualCut B a b :=
  ⟨D.t₁ y, (D.t₁ y).property, ((D.upstream y).1 + D.x₁ y, (D.upstream y).2),
    D.bridge y, (D.bridge y).property, D.jump y,
    D.g₁, D.hg₁, D.g₂, D.hg₂, D.x₂ y, D.g₃, D.hg₃⟩

noncomputable def image (p : PhasePoint × Y) : PhasePoint :=
  (D.actual B p.2).cut (D.t₂ p.2).property p.1

theorem measurable_image (h0 : 0 ∈ Icc a b) : Measurable (D.image B) :=
  rough_cut_measurable_parameters B h0 D.hg₁ D.hg₂ D.hg₃ D.t₁ D.t₂ D.bridge
    D.upstream D.x₁ D.x₂ D.jump D.ht₁ D.ht₂ D.hbridge D.hupstream D.hx₁ D.hx₂ D.hjump

noncomputable def parentPosition (p : Y × R3) : R3 :=
  ((D.actual B p.1).parent p.2 (D.t₂ p.1)).1

set_option maxHeartbeats 2000000 in
theorem parentPosition_measurable : Measurable (D.parentPosition B) := by
  have hfirst : Measurable (fun p : Y × R3 =>
      ((D.upstream p.1).1 + D.x₁ p.1, (D.upstream p.1).2 + p.2)) :=
    ((D.hupstream.fst.comp measurable_fst).add (D.hx₁.comp measurable_fst)).prodMk
      ((D.hupstream.snd.comp measurable_fst).add measurable_snd)
  have hbridge : Measurable (fun p : Y × R3 =>
      B.transport D.hg₁ (D.t₁ p.1) ((D.upstream p.1).1 + D.x₁ p.1, (D.upstream p.1).2 + p.2)
        (D.bridge p.1) + D.jump p.1) :=
    ((B.continuous_transport D.hg₁).measurable.comp
      ((D.ht₁.comp measurable_fst).prodMk (hfirst.prodMk (D.hbridge.comp measurable_fst)))).add
      (D.hjump.comp measurable_fst)
  exact ((B.continuous_transport D.hg₂).measurable.comp
    ((D.hbridge.comp measurable_fst).prodMk (hbridge.prodMk (D.ht₂.comp measurable_fst)))).fst

theorem response_measurable :
    Measurable (fun p : Y × R3 => fderiv ℝ (fun u => D.parentPosition B (p.1,u)) p.2) := by
  refine rough_measurable_param_fderiv (D.parentPosition B) (D.parentPosition_measurable B) ?_
  intro y u
  obtain ⟨M, P, _, _, hh, _⟩ := (D.actual B y).parent_variational u
  exact (hh (D.t₂ y) (D.t₂ y).property).1.differentiableAt

/-- The good set is Borel jointly in the incoming phase data, pin
parameters, and both ordinary velocities. The last condition keeps the
new root in the prescribed bounded phase region. -/
noncomputable def good (R δ : ℝ) (Q : Set PhasePoint) : Set (PhasePoint × Y) :=
  {p | δ ≤ ‖p.1.1‖ ∧ δ ≤ ‖p.1.2‖ ∧ ‖p.1.1‖ ≤ R ∧
    ¬ (∃ x : R3, x ≠ 0 ∧
      ‖fderiv ℝ (fun u => D.parentPosition B (p.2,u)) p.1.1 x‖ ≤ δ * ‖x‖) ∧ D.image B p ∈ Q}

theorem good_measurable (h0 : 0 ∈ Icc a b) (R δ : ℝ) {Q : Set PhasePoint} (hQ : MeasurableSet Q) :
    MeasurableSet (D.good B R δ Q) := by
  have hre : Measurable (fun p : PhasePoint × Y => (p.2, p.1.1)) :=
    measurable_snd.prodMk measurable_fst.fst
  have h := (D.response_measurable B).comp hre
  exact (measurableSet_le measurable_const measurable_fst.fst.norm).inter
    ((measurableSet_le measurable_const measurable_fst.snd.norm).inter
      ((measurableSet_le measurable_fst.fst.norm measurable_const).inter
        ((h (rough_badOperator_closed δ).measurableSet).compl.inter (D.measurable_image B h0 hQ))))

theorem good_expansion (R δ : ℝ) (Q : Set PhasePoint) {p : PhasePoint × Y}
    (hp : p ∈ D.good B R δ Q) (v : R3) :
    δ * ‖v‖ ≤ ‖fderiv ℝ (fun u => D.parentPosition B (p.2,u)) p.1.1 v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · exact le_of_lt (lt_of_not_ge (fun hh => hp.2.2.2.1 ⟨v,hv,hh⟩))

end RoughGoodCutData
end CoulombR3.Section2
