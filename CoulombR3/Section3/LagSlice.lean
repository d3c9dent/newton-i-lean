import CoulombR3.Section3.SpeedRepeatTheorem
import CoulombR3.Section3.LagSpread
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

variable {f g : (V → X) → ℝ≥0∞} {S : V → Set X} {E : Set (V → X)}

/-- A finite product integral with all coordinates off `s` frozen. -/
lemma bounded_box (μ : V → Measure X) [∀ i, SigmaFinite (μ i)]
    (s : Finset V) (base : V → X) (S : V → Set X)
    (ms : ∀ i ∈ s, MeasurableSet (S i)) (hf : Measurable f)
    (fits : ∀ p, (∀ j ∉ s, p j = base j) → f p ≠ 0 → f p ≤ K ∧ ∀ j ∈ s, p j ∈ S j) :
    lmarginal μ s f base ≤ K * ∏ j ∈ s, μ j (S j) := by
  induction s using Finset.induction_on generalizing base with
  | empty =>
    simp only [lmarginal_empty,Finset.prod_empty,mul_one]
    by_cases e : f base = 0
    · rw [e];exact bot_le
    exact (fits base (fun _ _ => rfl) e).1
  | @insert i s hi ih =>
    rw [lmarginal_insert f hf hi,Finset.prod_insert hi,mul_left_comm]
    let P := K * ∏ j ∈ s, μ j (S j)
    rw [mul_comm, ←lintegral_indicator_const (ms i (Finset.mem_insert_self ..)) P]
    refine lintegral_mono fun x => ?_
    by_cases yes : x ∈ S i
    · rw [indicator_of_mem yes]
      refine ih _ (fun j h => ms _ (Finset.mem_insert_of_mem h)) ?_
      intro p eq nz
      have h := fits p (fun j h => (eq j (not_or.mp (mt Finset.mem_insert.mpr h)).2).trans
        (update_of_ne (not_or.mp (mt Finset.mem_insert.mpr h)).1 ..)) nz
      exact ⟨h.1,fun j e => h.2 j (Finset.mem_insert_of_mem e)⟩
    rw [indicator_of_notMem yes]
    have z : lmarginal μ s f (update base i x) = lmarginal μ s 0 (update base i x) := by
      unfold lmarginal
      apply lintegral_congr
      intro y
      change f _ = 0
      by_contra h
      have e := fits (updateFinset (update base i x) s y) (fun j b => by
        obtain ⟨ne,nj⟩ := not_or.mp (mt Finset.mem_insert.mpr b)
        simp [updateFinset_def,nj,ne]) h
      exact yes (by simpa [updateFinset_def,hi] using e.2 i (Finset.mem_insert_self ..))
    rw [z]
    simp [lmarginal]

lemma slice_box (μ : V → Measure X) [∀ i, SigmaFinite (μ i)]
    (s : Finset V) (base : V → X) (S : V → Set X) (hi : i ∈ s)
    (ms : ∀ j ∈ s.erase i, MeasurableSet (S j)) (hf : Measurable f)
    (fits : ∀ p, (∀ j ∉ s, p j = base j) → f p ≠ 0 → ∀ j ∈ s.erase i, p j ∈ S j)
    (cost : ∀ p, (∀ j ∉ s, p j = base j) → (∫⁻ u, f (update p i u) ∂μ i) ≤ K) :
    lmarginal μ s f base ≤ K * ∏ j ∈ s.erase i, μ j (S j) := by
  rw [lmarginal_erase' f hf hi]
  have m := hf.lmarginal (s:={i}) μ
  rw [lmarginal_singleton] at m
  refine bounded_box μ _ _ S ms m ?_
  intro p p₀ nz
  refine ⟨cost _ (fun j h => p₀ j (fun e => h (Finset.mem_erase.mp e).2)),?_⟩
  by_contra! neg
  obtain ⟨j,h,t⟩ := neg
  apply nz
  apply (lintegral_eq_zero_iff (μ:=μ i) (hf.comp (measurable_update (a:=i) p))).mpr
  filter_upwards with u
  by_contra q
  have a := fits (update p i u) (fun k b => by
    rw [update_of_ne (show k ≠ i from fun e => b (e ▸ hi))]
    exact p₀ _ (fun e => b (Finset.mem_erase.mp e).2)) q j h
  exact t (by rwa [update_of_ne (Finset.mem_erase.mp h).1] at a)

end
end CoulombR3.Section3.Lag
