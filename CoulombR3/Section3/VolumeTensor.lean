import CoulombR3.Section3.CoordinatesLayout
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}

variable {X I : Type} [MeasurableSpace X] [Fintype I]

lemma measurable_tensor {f : I → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x : I → X => ∏ i, f i (x i)) :=
  Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))

lemma tensor_fin (μ : Fin n → Measure X) [∀ j, SigmaFinite (μ j)]
    (f : Fin n → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ z, ∏ i, f i (z i) ∂Measure.pi μ) = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
    let g := fun i : Fin n => f i.succ
    let h := fun i : Fin n => μ i.succ
    let Y := fun z : Fin n → X => ∏ i, g i (z i)
    have m : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi h)) := by
      simpa only [e,h,Fin.succAbove_zero] using measurePreserving_piFinSuccAbove μ 0
    have a : (fun z => ∏ i, f i (z i)) =
        fun z => f 0 (e z).1 * Y (e z).2 := by
      funext z
      rw [Fin.prod_univ_succ]
      change _ = f 0 (z 0) * ∏ i : Fin n, f i.succ (z ((0 : Fin (n+1)).succAbove i))
      simp only [Fin.succAbove_zero]
    rw [a,m.lintegral_comp_emb e.measurableEmbedding
      (fun z : X × (Fin n → X) => f 0 z.1 * Y z.2),Fin.prod_univ_succ]
    have u : Measurable Y := measurable_tensor (fun i => hf i.succ)
    rw [lintegral_prod_mul (hf 0).aemeasurable u.aemeasurable]
    exact congrArg (_ * ·) (ih h g (fun i => hf i.succ))

theorem tensor (μ : I → Measure X) [∀ j, SigmaFinite (μ j)] (f : I → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ z, ∏ i, f i (z i) ∂Measure.pi μ) = ∏ i, ∫⁻ y, f i y ∂μ i := by
  let e := (Fintype.equivFin I).symm
  let j := MeasurableEquiv.piCongrLeft (fun _ => X) e
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb j.measurableEmbedding,
    ← e.prod_comp (fun i => ∫⁻ y, f i y ∂μ i)]
  apply Eq.trans _ (tensor_fin (fun i => μ (e i)) (fun i => f (e i)) fun i => hf (e i))
  apply lintegral_congr
  intro z
  exact (Fintype.prod_equiv e _ _ (fun i => congrArg (f (e i))
    (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => X) e z i).symm)).symm

theorem density_pi (μ : I → Measure X) [∀ j, SigmaFinite (μ j)]
    (f : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (fin : ∀ i y, f i y ≠ ⊤) :
    (Measure.pi fun i => (μ i).withDensity (f i)) =
    (Measure.pi μ).withDensity fun y => ∏ i, f i (y i) := by
  have : ∀ i, SigmaFinite ((μ i).withDensity (f i)) :=
    fun i => SigmaFinite.withDensity_of_ne_top' (fin i)
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.pi countable_univ fun i _ => hs i),Measure.restrict_pi_pi]
  simp_rw [withDensity_apply _ (hs _)]
  exact tensor (fun i => (μ i).restrict (s i)) f hf

end
end CoulombR3.Section3.TreeVolume
