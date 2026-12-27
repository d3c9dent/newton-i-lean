import CoulombR3.Section3.PlainCycles
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}


/-! Compact restrictions and their projections in the last step of the volume estimate.
The image is taken on the graph of the Borel map. This also treats discontinuous
choices of anchors, half-open bridge cells, and sections of the resulting event. -/

variable {X Y : Type} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

theorem compact_core (μ : Measure X) [IsFiniteMeasure μ] {S : Set X} (m : MeasurableSet S) :
    ∃ K : ℕ → Set X, (∀ n, K n ⊆ S ∧ IsCompact (K n)) ∧
      ∀ᵐ x ∂μ, x ∈ S → ∃ n, x ∈ K n := by
  choose K l c u using fun n : ℕ => m.exists_isCompact_sdiff_lt (measure_ne_top μ S)
    (show (n:ℝ≥0∞)⁻¹ ≠ 0 by simp)
  refine ⟨K,fun n => ⟨l n,c n⟩,ae_iff.mpr ?_⟩
  by_contra h
  obtain ⟨n,t⟩ := ENNReal.exists_inv_nat_lt h
  exact (u n).not_ge <| t.le.trans <| measure_mono <| by
    intro x hx
    exact ⟨Classical.byContradiction fun a => hx (fun m => False.elim (a m)),fun y => hx (fun _ => ⟨n,y⟩)⟩

theorem project_core (μ : Measure X) [SFinite μ] {S : Set X} (m : MeasurableSet S)
    {f : X → Y} (h : Measurable f) :
    ∃ T : Set Y, MeasurableSet T ∧ T ⊆ f '' S ∧
      ∀ᵐ x ∂μ, x ∈ S → f x ∈ T := by
  obtain ⟨ν,fin,dom,_⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  let g : X → X × Y := fun x => (x,f x)
  have mg : Measurable g := measurable_id.prodMk h
  let Q := {z : X × Y | z.1 ∈ S ∧ f z.1 = z.2}
  have mq : MeasurableSet Q :=
    (m.preimage measurable_fst).inter (measurableSet_eq_fun (h.comp measurable_fst) measurable_snd)
  obtain ⟨K,a,b⟩ := compact_core (ν.map g) mq
  refine ⟨⋃ n, Prod.snd '' K n, MeasurableSet.iUnion
    (fun n => ((a n).2.image continuous_snd).measurableSet),?_,?_⟩
  · intro y m
    obtain ⟨n,z,u,rfl⟩ := mem_iUnion.mp m
    exact ⟨z.1, (a n).1 u⟩
  refine ((ae_of_ae_map mg.aemeasurable b).filter_mono dom.ae_le).mono ?_
  intro x t u
  obtain ⟨n,l⟩ := t ⟨u,rfl⟩
  exact mem_iUnion.mpr ⟨n,g x,l,rfl⟩
end
end CoulombR3.Section3.FirstEquality
