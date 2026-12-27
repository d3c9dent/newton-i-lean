import CoulombR3.Section2.FieldConvolution
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000

theorem sup_integrable {T M : ℝ} (ht : 0 ≤ T) {J : ℝ → R3 → R3 →L[ℝ] R3}
    (hc : ContinuousOn (uncurry J) (Icc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖J t x‖ ≤ M) :
    IntegrableOn (fun t => ⨆ x, ‖J t x‖) (Icc 0 T) := by
  let p := fun t : ℝ => max 0 (min T t)
  have hp : Continuous p := by unfold p; fun_prop
  have hm (t) : p t ∈ Icc 0 T := ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩
  have bdd (t) : BddAbove (range fun x => ‖J (p t) x‖) := ⟨M,by
    rintro _ ⟨x,rfl⟩
    exact hb _ (hm t) x⟩
  have hl : LowerSemicontinuous (fun t => ⨆ x, ‖J (p t) x‖) := by
    apply lowerSemicontinuous_ciSup (f := fun x t => ‖J (p t) x‖) bdd
    intro x
    exact (hc.comp_continuous (hp.prodMk continuous_const) (fun t => ⟨hm t,mem_univ x⟩)).norm.lowerSemicontinuous
  have hi : IntegrableOn (fun t => ⨆ x, ‖J (p t) x‖) (Icc 0 T) := by
    refine (integrableOn_const (C := M) (isCompact_Icc (a := 0) (b := T)).measure_lt_top.ne).mono'
      hl.measurable.aestronglyMeasurable (Eventually.of_forall ?_)
    intro t
    rw [Real.norm_of_nonneg ((norm_nonneg (J (p t) 0)).trans (le_ciSup (bdd t) 0))]
    exact ciSup_le (hb _ (hm t))
  exact hi.congr_fun (fun t h => by simp [p,min_eq_right h.2,max_eq_right h.1]) measurableSet_Icc
end
end CoulombR3.Section2.Background
