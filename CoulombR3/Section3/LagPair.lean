import CoulombR3.Section3.LagSlice
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Lag
open Section1 Section2 SimpleGraph TreeVolume VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : ExtendedBackground} {data : RoughFieldData B.Tbar B.T} {L : RoughSpatialField}

lemma charge_pair (μ : V → Measure X) [∀ i, SigmaFinite (μ i)] [Nonempty X]
    {E : Set (V → X)} (mE : MeasurableSet E) (ne : j ≠ i)
    (S : V → Set X) (ms : ∀ k, MeasurableSet (S k))
    (fits : ∀ p ∈ E, ∀ k, k ≠ i → k ≠ j → p k ∈ S k)
    (pay : ∀ p, μ i {u | update p i u ∈ E} ≤ K)
    (next : ∀ p, ∀ A : Set X, MeasurableSet A →
      (∀ u ∈ A, ∃ v, update (update p j u) i v ∈ E) → μ j A ≤ M) :
    Measure.pi μ E ≤ K * M * ∏ k ∈ (Finset.univ.erase i).erase j, μ k (S k) := by
  let f := E.indicator (1 : (V → X) → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator mE
  let g := fun p => ∫⁻ u, f (update p i u) ∂μ i
  have mg : Measurable g := by
    have h := hf.lmarginal (s:={i}) μ
    rwa [lmarginal_singleton] at h
  have val (p : V → X) : g p = μ i {u | update p i u ∈ E} := by
    change g p = μ i (update p i ⁻¹' E)
    rw [←lintegral_indicator_one (mE.preimage (measurable_update (a:=i) p))]
    exact lintegral_congr (fun u => by simp [f, indicator])
  have hit (p : V → X) (nz : g p ≠ 0) : ∃ u, update p i u ∈ E :=
    nonempty_of_measure_ne_zero ((val p) ▸ nz : μ i {u | update p i u ∈ E} ≠ 0)
  rw [← lintegral_indicator_one mE,lintegral_eq_lmarginal_univ (Classical.arbitrary (V → X)),
    lmarginal_erase' f hf (Finset.mem_univ i)]
  refine slice_box μ _ _ S (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ j⟩)
    (fun k _ => ms k) mg ?_ ?_
  · intro p _ nz k h
    obtain ⟨u,u₁⟩ := hit p nz
    obtain ⟨nj,h'⟩ := Finset.mem_erase.mp h
    have ni := (Finset.mem_erase.mp h').1
    simpa only [update_of_ne ni] using fits _ u₁ k ni nj
  intro p _
  let A := {u | g (update p j u) ≠ 0}
  have m : MeasurableSet A := (measurableSet_eq_fun (mg.comp (measurable_update (a:=j) p)) measurable_const).compl
  have t := next p A m (fun u h => hit _ h)
  refine le_trans ?_ (mul_le_mul' le_rfl t)
  rw [←lintegral_indicator_const m]
  apply lintegral_mono
  intro u
  change g (update p j u) ≤ _
  by_cases h : u ∈ A
  · rw [indicator_of_mem h,val];exact pay _
  rw [indicator_of_notMem h,not_not.mp (show ¬g (update p j u) ≠ 0 from h)]

end
end CoulombR3.Section3.Lag
