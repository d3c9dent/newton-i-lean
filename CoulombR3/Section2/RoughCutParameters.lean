import CoulombR3.Section2.RoughActualCut

/-! Joint dependence on ordinary pin coordinates with the hard
forcings frozen. -/

open Set MeasureTheory Filter
open scoped Topology

namespace CoulombR3.Section2


open CoulombR3.Section1

noncomputable def RoughSpatialField.transport (B : RoughSpatialField) {a b : ℝ}
    {g : ℝ → R3} (hg : IntegrableOn g (Icc a b))
    (s : Icc a b) (z : PhasePoint) (t : Icc a b) : PhasePoint :=
  (B.flow s.property hg).atPhase z t

theorem RoughSpatialField.continuous_transport (B : RoughSpatialField) {a b : ℝ}
    {g : ℝ → R3} (hg : IntegrableOn g (Icc a b)) :
    Continuous (fun p : Icc a b × PhasePoint × Icc a b => B.transport hg p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let U (t : Icc a b) := B.transport hg p.1 p.2.1 t
  let K := Real.exp (max 1 B.lip * (b - a))
  have hU : Continuous U :=
    continuousOn_iff_continuous_domRestrict.mp ((B.flow p.1.property hg).continuousOn p.2.1)
  have hinit : U p.1 = p.2.1 := (B.flow p.1.property hg).initial p.1.property p.2.1
  let d₁ (q : Icc a b × PhasePoint × Icc a b) := dist q.2.1 (U q.1)
  let d₂ (q : Icc a b × PhasePoint × Icc a b) := dist (U q.2.2) (U p.2.2)
  have h₁ : Tendsto d₁ (𝓝 p) (𝓝 0) := by
    have h : Continuous d₁ := continuous_snd.fst.dist (hU.comp continuous_fst)
    have hval : d₁ p = 0 := by dsimp only [d₁]; rw [hinit, dist_self]
    have ht : Tendsto _ (𝓝 p) (𝓝 (d₁ p)) := h.continuousAt
    rwa [hval] at ht
  have h₂ : Tendsto d₂ (𝓝 p) (𝓝 0) := by
    have h : Continuous d₂ := (hU.comp continuous_snd.snd).dist continuous_const
    have hval : d₂ p = 0 := dist_self _
    have ht : Tendsto _ (𝓝 p) (𝓝 (d₂ p)) := h.continuousAt
    rwa [hval] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hs : Tendsto (fun q => K * d₁ q + d₂ q) (𝓝 p) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul h₁).add h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => dist_nonneg)
  intro q
  have hr : B.transport hg q.1 (U q.1) q.2.2 = U q.2.2 :=
    B.flow_restart p.1.property q.1.property q.2.2.property hg p.2.1
  have h := (B.flow_uniform_lip q.1.property q.2.2.property hg).dist_le_mul q.2.1 (U q.1)
  rw [show (B.flow q.1.property hg).atPhase (U q.1) q.2.2 = U q.2.2 from hr] at h
  exact (dist_triangle _ (U q.2.2) _).trans (add_le_add h le_rfl)

set_option maxHeartbeats 4000000 in
/-- The ordinary pin times, phase offsets, and the upstream phase can
vary jointly. The hard-vertex forces are held fixed. -/
theorem rough_cut_measurable_parameters (B : RoughSpatialField) {a b : ℝ}
    (h0 : 0 ∈ Icc a b) {g₁ g₂ g₃ : ℝ → R3}
    (hg₁ : IntegrableOn g₁ (Icc a b)) (hg₂ : IntegrableOn g₂ (Icc a b))
    (hg₃ : IntegrableOn g₃ (Icc a b))
    {Y : Type*} [MeasurableSpace Y]
    (t₁ t₂ tₘ : Y → Icc a b) (up : Y → PhasePoint) (x₁ x₂ : Y → R3)
    (offset : Y → PhasePoint)
    (ht₁ : Measurable t₁) (ht₂ : Measurable t₂) (htₘ : Measurable tₘ)
    (hup : Measurable up) (hx₁ : Measurable x₁) (hx₂ : Measurable x₂)
    (hoffset : Measurable offset) :
    let C (y : Y) : RoughActualCut B a b := ⟨t₁ y, (t₁ y).property,
      ((up y).1 + x₁ y, (up y).2), tₘ y, (tₘ y).property, offset y,
      g₁, hg₁, g₂, hg₂, x₂ y, g₃, hg₃⟩
    Measurable (fun p : PhasePoint × Y => (C p.2).cut (t₂ p.2).property p.1) := by
  have ht1 := ht₁.comp (measurable_snd : Measurable (Prod.snd : PhasePoint × Y → Y))
  have ht2 := ht₂.comp (measurable_snd : Measurable (Prod.snd : PhasePoint × Y → Y))
  have htm := htₘ.comp (measurable_snd : Measurable (Prod.snd : PhasePoint × Y → Y))
  have hu := hup.comp (measurable_snd : Measurable (Prod.snd : PhasePoint × Y → Y))
  have hx1 := hx₁.comp (measurable_snd : Measurable (Prod.snd : PhasePoint × Y → Y))
  have hx2 := hx₂.comp (measurable_snd : Measurable (Prod.snd : PhasePoint × Y → Y))
  have ho := hoffset.comp (measurable_snd : Measurable (Prod.snd : PhasePoint × Y → Y))
  have hw : Measurable (fun p : PhasePoint × Y => (((up p.2).1 + x₁ p.2), (up p.2).2 + p.1.1)) :=
    (hu.fst.add hx1).prodMk (hu.snd.add measurable_fst.fst)
  have hmid := (B.continuous_transport hg₁).measurable.comp (ht1.prodMk (hw.prodMk htm))
  have hparent := (B.continuous_transport hg₂).measurable.comp
    (htm.prodMk ((hmid.add ho).prodMk ht2))
  have hh := (B.continuous_transport hg₃).measurable.comp
    (ht2.prodMk (((hparent.fst.add hx2).prodMk (hparent.snd.add
      (measurable_fst.snd : Measurable (fun p : PhasePoint × Y => p.1.2)))).prodMk
      (measurable_const (a := (⟨0,h0⟩ : Icc a b)))))
  exact hh

end CoulombR3.Section2
