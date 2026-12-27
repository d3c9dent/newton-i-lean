import CoulombR3.Section3.VolumeChart
import CoulombR3.Section3.VolumeCover
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {I V : Type} [Fintype I] [Fintype V]  {s L : ℝ} {w : ℕ}

scoped instance arraySigma (V : Type) [Fintype V] : SigmaFinite (volume : Measure (Phases V)) :=
  Measure.pi.sigmaFinite (fun _ : V => (volume : Measure PhasePoint))

/-- Integrating over the initial phases at fixed times and exterior.
The labels of the cubes can depend on a witness. -/
theorem kernel {X : Type} [MeasureSpace X]
    {S : Set (Phases I)} {f : Phases I → Phases I} {p : Phases I → ℝ≥0∞}
    {h : X × Phases V → ℝ≥0∞}
    (e : Phases I ≃ᵐ X × Phases V)
    (split : MeasurePreserving e volume (volume.prod volume))
    (hS : MeasurableSet S) (hp : Measurable p) (hh : Measurable h)
    (inj : InjOn f S) (det : ∀ x ∈ S, ContDiffAt ℝ ∞ f x ∧ 1/2 ≤ |(fderiv ℝ f x).det|)
    (sp : 0 < s) (card : Fintype.card V ≤ w)
    (R : Phases I → (V → Cell) → Prop)
    (assign : ∀ x ∈ S, ∃ m, R x m)
    (dia : ∀ x ∈ S, ∀ y ∈ S, (e (f x)).1 = (e (f y)).1 →
      ∀ m, R x m → R y m → ‖(e (f x)).2 - (e (f y)).2‖ ≤ L*s)
    (dom : ∀ x ∈ S, ∀ m, R x m → ∀ u ∈ cube s m, p x ≤ h ((e (f x)).1,u)) :
    (∫⁻ x in S, p x) ≤ (2 * cubeFee w L) * ∫⁻ z, h z ∂(volume.prod volume) := by
  have : (volume : Measure (Phases I)).IsAddHaarMeasure := arrayHaar
  obtain ⟨g,mg,supp,pay⟩ := chart volume hS hp inj det
  apply pay.trans
  rw [mul_assoc,← (split.symm e).lintegral_comp_emb e.symm.measurableEmbedding g,
    lintegral_prod (fun z => g (e.symm z)) (mg.comp e.symm.measurable).aemeasurable,
    lintegral_prod h hh.aemeasurable,← lintegral_const_mul' (cubeFee w L) _
      (ENNReal.ofReal_ne_top)]
  apply mul_le_mul_right
  apply lintegral_mono
  intro a
  let P := fun (b : Phases V) (m : V → Cell) => ∃ x ∈ S, e (f x) = (a,b) ∧ R x m ∧ p x = g (e.symm (a,b))
  refine fibre_spread sp card _ _ P ?_ ?_ ?_
  · intro b nz
    obtain ⟨x,hx,eq,l⟩ := supp _ nz
    obtain ⟨m,hm⟩ := assign x hx
    exact ⟨m,x,hx,(congrArg e eq).trans (e.apply_symm_apply _),hm,l⟩
  · rintro b b' m ⟨x,hx,q,r,_⟩ ⟨y,hy,q',r',_⟩
    have l := dia x hx y hy (by rw [q,q']) m r r'
    rw [q,q'] at l
    exact l
  rintro b m ⟨x,hx,q,r,l⟩ y hy
  have d := dom x hx m r y hy
  rw [q,l] at d
  exact d

end
end CoulombR3.Section3.TreeVolume
