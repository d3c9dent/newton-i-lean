import CoulombR3.Section3.RetainSpan
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoreGraph Lag FirstEquality
open SimpleGraph.Walk Reduction.Blocks

variable {W I X : Type} [Fintype I] [DecidableEq W] [DecidableEq I]
    [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {T S A : Finset W} {i : I → W}
    {f : (I → X) → ℝ≥0∞} {g : (W → X) → ℝ≥0∞} {K : ℝ≥0∞}

/-- Split a finite product by the injective labelling of the retained
coordinates. The bound on the other coordinates may depend on the frozen
data but must be uniform in the retained coordinates. -/
lemma separate (inj : Injective i) (cover : A = Finset.univ.image i ∪ T)
    (out : ∀ j, i j ∉ T) (mf : Measurable f) (mg : Measurable g)
    (cheap : ∀ y, lmarginal (fun _ : W => (volume : Measure X)) T g y ≤ K)
    (x : W → X) :
    lmarginal (fun _ => volume) A (fun z => f (z ∘ i) * g z) x ≤
      (∫⁻ u, f u) * K := by
  let μ := fun _ : W => (volume : Measure X)
  let u := fun z : W → X => z ∘ i
  have mu : Measurable u := Measurable.of_eval fun j => measurable_pi_apply (i j)
  have d : Disjoint (Finset.univ.image i) T := by
    rw [Finset.disjoint_left]
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact out j
  have split (y : W → X) :
      lmarginal μ T (fun z => f (u z) * g z) y ≤ f (u y) * K := by
    refine le_trans ?_ (mul_le_mul' le_rfl (cheap y))
    unfold lmarginal
    rw [← lintegral_const_mul _ (show Measurable fun z => g (updateFinset y T z) from
      mg.comp measurable_updateFinset)]
    refine lintegral_mono fun z => ?_
    have e : u (updateFinset y T z) = u y := by
      funext j
      simp [u,updateFinset_def,out j]
    dsimp only
    rw [e]
  have m : Measurable (fun z => f (u z) * g z) := (mf.comp mu).mul mg
  change lmarginal μ A (fun z => f (u z) * g z) x ≤ _
  rw [cover,lmarginal_union μ _ m d]
  refine (lmarginal_mono (g:=fun z => f (u z)*K) split x).trans_eq ?_
  have h : lmarginal μ (Finset.univ.image i) (f ∘ u) x = ∫⁻ z, f z := by
    have e := lmarginal_image (μ:=μ) inj Finset.univ (f:=f) mf x
    rw [lmarginal_univ] at e
    exact e
  rw [←h]
  unfold lmarginal
  exact lintegral_mul_const K ((mf.comp mu).comp measurable_updateFinset)

lemma many_marks (H : W → X → ℝ≥0∞) (m : ∀ i, Measurable (H i))
    (S : Finset W) (z : W → X) :
    lmarginal (fun _ => volume) S (fun t => ∏ e ∈ S, H e (t e)) z =
      ∏ e ∈ S, ∫⁻ y, H e y := by
  unfold lmarginal
  rw [← Finset.prod_coe_sort S (fun e => ∫⁻ y, H e y),
    ← tensor (fun _ => volume) (fun i : S => H i.val) (fun i => m _)]
  apply lintegral_congr
  intro t
  dsimp only
  rw [← Finset.prod_coe_sort S]
  exact Finset.prod_congr rfl fun i _ => by simp [updateFinset_def]

end
end CoulombR3.Section3.TwoChords
