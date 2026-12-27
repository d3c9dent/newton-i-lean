import NewtonI.Start.Cycles
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartRegular.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


open Reduction
variable {b σ ζ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}

def Regular (F : NewtonBackground) (x : V → Pt) :=
  (∀ i, supported F (x i)) ∧ Injective fun i => (x i).1

def coincidence (z : Pt) := z.1 = 0

lemma coincidence_meas : MeasurableSet {z : Pt | coincidence z} :=
  measurable_fst (measurableSet_singleton 0)

def collision (F : NewtonBackground) : Kernel F where
  f := {z : Pt | coincidence z}.indicator (fun _ => 1)
  even z := by by_cases h : z.1 = 0 <;> simp [indicator,coincidence,h]
  meas := measurable_const.indicator coincidence_meas
  price := 0
  one x := by
    refine (with_law F x _ (measurable_const.indicator coincidence_meas)).trans ?_
    have eq : {z : Pt | coincidence z} = ({0} : Set R3) ×ˢ (univ : Set R3) := by
      ext x; simp [coincidence]
    rw [lintegral_indicator coincidence_meas,lintegral_const,Measure.restrict_apply_univ,
      eq, Measure.volume_eq_prod,Measure.prod_prod]
    simp

lemma collision_null (F : NewtonBackground) {i j : V} (h : i ≠ j) :
    iid F V {x | (x i).1 = (x j).1} = 0 := by
  refine le_antisymm ((Kernel.event_le ((collision F).val_meas i j) ?_).trans
    ((collision F).single h)) bot_le
  intro x hx
  change (x i).1 = (x j).1 at hx
  simp [Kernel.val,collision,coincidence,indicator,hx]

lemma regular_ae (F : NewtonBackground) (V : Type) [Fintype V] :
    ∀ᵐ x ∂iid F V, Regular F x := by
  have a : ∀ᵐ x ∂iid F V, ∀ i, supported F (x i) := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : V => law F) i).quasiMeasurePreserving.ae
      (supported_ae F)
  have d : ∀ᵐ x ∂iid F V, ∀ i j, i ≠ j → (x i).1 ≠ (x j).1 := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases ne : i = j
    · simp [ne]
    simp only [ne_eq,ne,not_false_eq_true,true_implies,ae_iff,not_not]
    exact collision_null F ne
  filter_upwards [a,d] with x h e
  exact ⟨h,fun {i j} q => Classical.byContradiction fun ij => e i j ij q⟩

end
end NewtonI.Start
