import CoulombR3.Section3.VolumeTensor
import CoulombR3.Section3.VolumeKernel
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


variable {V : Type} [Fintype V] {B : ExtendedBackground}
def samples (B : ExtendedBackground) (V : Type) [Fintype V] :=
  Measure.pi fun _ : V => phaseDensity (B.f 0)
def cap (B : ExtendedBackground) := max 1 (⨆ z, ENNReal.ofReal (B.f 0 z))
lemma cap_nn (B : ExtendedBackground) : 1 ≤ cap B := le_max_left ..
lemma cap_fin (B : ExtendedBackground) : cap B ≠ ⊤ := by
  have b : (⨆ z, ENNReal.ofReal (B.f 0 z)) ≤ ENNReal.ofReal B.Cf :=
    iSup_le fun _ => ENNReal.ofReal_le_ofReal (B.hf_bound _ ⟨le_rfl,B.hT.le⟩ _)
  exact (max_lt ENNReal.one_lt_top (b.trans_lt ENNReal.ofReal_lt_top)).ne

scoped instance prob (B : ExtendedBackground) (V : Type) [Fintype V] :
    IsProbabilityMeasure (samples B V) := by
  have : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
  unfold samples
  infer_instance

lemma under_cap (B : ExtendedBackground) {p : Phases V → ℝ≥0∞} (m : Measurable p) :
    (∫⁻ x, p x ∂samples B V) ≤ cap B ^ Fintype.card V * ∫⁻ x, p x := by
  let f := fun (_ : V) z => ENNReal.ofReal (B.f 0 z)
  have u (i) : Measurable (f i) := (B.hf_meas 0).ennreal_ofReal
  change (∫⁻ x, p x ∂(Measure.pi fun i => volume.withDensity (f i))) ≤ _
  rw [density_pi (fun _ => volume) f u (fun _ _ => ENNReal.ofReal_ne_top),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_tensor u) m,
    ← lintegral_const_mul _ m]
  apply lintegral_mono
  intro x
  apply mul_le_mul_left
  rw [← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod fun i _ => (le_iSup (fun z => ENNReal.ofReal (B.f 0 z)) (x i)).trans
    (le_max_right ..)

theorem exterior (B : ExtendedBackground) (V : Set (Fin n)) {p : State n → ℝ≥0∞}
    {K : ℝ≥0∞} (mp : Measurable p)
    (h : ∀ y, (∫⁻ z : Phases V, p (fill y z)) ≤ K) :
    (∫⁻ a, p a ∂samples B (Fin n)) ≤ cap B ^ Fintype.card V * K := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => PhasePoint)
    (fun i => i ∈ V)
  have : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
  have a : MeasurePreserving e (samples B (Fin n))
      ((samples B V).prod (samples B {j : Fin n // j ∉ V})) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => phaseDensity (B.f 0)) _
  rw [← (a.symm e).lintegral_comp mp,lintegral_prod_symm (fun z => p (e.symm z))
    (mp.comp e.symm.measurable).aemeasurable]
  let W := {j : Fin n // j ∉ V}
  refine le_trans (b:=∫⁻ _u : Phases W, cap B ^ Fintype.card V * K ∂samples B W)
    (lintegral_mono ?_) (by simp)
  intro u
  let y := e.symm (0,u)
  have eq (z : Phases V) : e.symm (z,u) = fill y z := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · exact funext fun j => (fill_in _ _ j).symm
    funext j
    change u j = fill y z j.val
    rw [fill_out y z j.property]
    exact (congrFun (congrArg Prod.snd (e.apply_symm_apply (0,u))) j).symm
  simp_rw [eq]
  exact (under_cap B (mp.comp (fill_smooth y).continuous.measurable)).trans
    (mul_le_mul_right (h y) _)

end
end CoulombR3.Section3.TreeVolume
