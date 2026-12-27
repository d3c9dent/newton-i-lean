import CoulombR3.Section3.PlainSpecified
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}


variable {f : I → V} {μ : V → Measure ℝ} [∀ j, IsFiniteMeasure (μ j)]

abbrev Rest (f : I → V) := {j : V // j ∉ Set.range f}
def split (f : I → V) (t : V → ℝ) : (I → ℝ) × (Rest f → ℝ) :=
  (t ∘ f,fun i => t i.val)

theorem split_law (hf : Injective f) (μ : V → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] :
    MeasurePreserving (split f) (Measure.pi μ)
      ((Measure.pi (μ ∘ f)).prod (Measure.pi (fun j : Rest f => μ j.val))) := by
  let e : I ⊕ Rest f ≃ V := (Equiv.sumCongr (Equiv.ofInjective f hf)
    (Equiv.refl (Rest f))).trans (Equiv.sumCompl fun j => j ∈ Set.range f)
  have t := measurePreserving_sumPiEquivProdPi (X:=fun _ => ℝ) (fun j => μ (e j))
  have g := (measurePreserving_piCongrLeft (α:=fun _ => ℝ) μ e).symm
  have eq : (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm =
      (fun x : V → ℝ => x ∘ e) := by
    funext x i
    let y := (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm x
    have h := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e y i
    rw [← MeasurableEquiv.coe_piCongrLeft] at h
    unfold y at h
    rw [MeasurableEquiv.apply_symm_apply] at h
    exact h.symm
  rw [eq] at g
  exact t.comp g

theorem marginal (hf : Injective f) (μ : V → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] :
    (Measure.pi μ).map (fun t : V → ℝ => t ∘ f) =
      (∏ j : Rest f, μ j.val univ) • Measure.pi (μ ∘ f) := by
  have h := split_law hf μ
  change (Measure.pi μ).map (Prod.fst ∘ split f) = _
  rw [← Measure.map_map measurable_fst h.measurable,h.map_eq,Measure.map_fst_prod,Measure.pi_univ]
end
end CoulombR3.Section3.FirstEquality
