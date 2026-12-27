import NewtonI.Coordinates.Paper
import NewtonI.Energy.Slice
import CoulombR3.Section3.VolumeTensor
import CoulombR3.Section3.VolumeCover

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates
variable {n : ℕ} {V : Set (Fin n)} {I : NewtonBackground} {C : ℝ≥0∞}
variable {V₀ : Type} [Fintype V₀]
section
variable {V : Type} [Fintype V]

def samples (B : NewtonBackground) (V : Type) [Fintype V] :=
  Measure.pi fun _ : V => phaseDensity (B.f 0)
def cap (B : NewtonBackground) := ENNReal.ofReal B.Cf

scoped instance prob (B : NewtonBackground) (V : Type) [Fintype V] :
    IsProbabilityMeasure (samples B V) := by
  have : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
  unfold samples
  infer_instance

lemma under_cap (B : NewtonBackground) {p : Phases V → ℝ≥0∞} (m : Measurable p) :
    (∫⁻ x, p x ∂samples B V) ≤ cap B ^ Fintype.card V * ∫⁻ x, p x := by
  let f := fun (_ : V) z => ENNReal.ofReal (B.f 0 z)
  have u (i) : Measurable (f i) := (B.hf_meas 0).ennreal_ofReal
  change (∫⁻ x, p x ∂(Measure.pi fun i => volume.withDensity (f i))) ≤ _
  rw [CoulombR3.Section3.TreeVolume.density_pi (fun _ => volume) f u (fun _ _ => ENNReal.ofReal_ne_top),
    lintegral_withDensity_eq_lintegral_mul _ (CoulombR3.Section3.TreeVolume.measurable_tensor u) m,
    ← lintegral_const_mul _ m]
  apply lintegral_mono
  intro x
  apply mul_le_mul_left
  rw [← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal (B.hf_bound _ ⟨le_rfl,B.hT.le⟩ _)

theorem exterior (B : NewtonBackground) (V : Set (Fin n)) {p : State n → ℝ≥0∞}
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

lemma inverse_bound {f : Phases V → Phases V} {L D : Set (Phases V)}
    (hf : InvertibleOn f D) (hl : MeasurableSet L) (sub : L ⊆ D) :
    volume L ≤ 2 * volume (f '' L) := by
  letI : (volume : Measure (Phases V)).IsAddHaarMeasure :=
    CoulombR3.Section3.TreeVolume.arrayHaar
  have diff : ∀ x ∈ L, HasFDerivWithinAt f (fderiv ℝ f x) L x := fun x hx =>
    ((hf.2 x (sub hx)).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hl diff (hf.1.mono sub),
    ← lintegral_const_mul' _ _ (by norm_num)]
  have eq : volume L = ∫⁻ _ : Phases V in L, (1 : ℝ≥0∞) := by simp
  rw [eq]
  apply setLIntegral_mono' hl
  intro x hx
  have ge := ENNReal.ofReal_le_ofReal (hf.2 x (sub hx)).2
  exact le_trans (by norm_num [ENNReal.ofReal_div_of_pos]; rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]) (mul_le_mul_right ge _)

theorem sample_chart (I : NewtonBackground) {S : Set (State n)} (ms : MeasurableSet S)
    (f : State n → Phases V → Phases V) (D : State n → Set (Phases V))
    (reg : ∀ y, InvertibleOn (f y) (D y))
    (sub : ∀ y, fill y ⁻¹' S ⊆ D y)
    (cost : ∀ y, volume (f y '' (fill y ⁻¹' S)) ≤ C) :
    product I.seedLaw n S ≤ cap I ^ Fintype.card V * (2*C) := by
  let p := S.indicator (fun _ => (1:ℝ≥0∞))
  have m : Measurable p := measurable_const.indicator ms
  change samples I (Fin n) S ≤ _
  rw [← lintegral_indicator_one ms]
  apply exterior I V m
  intro y
  have ml : MeasurableSet (fill (V:=V) y ⁻¹' S) := (fill_smooth y).continuous.measurable ms
  rw [show (fun z : Phases V => p (fill y z)) = (fill y ⁻¹' S).indicator (fun _ => 1) from
    funext fun _ => (Set.indicator_comp_right (fill y)).symm,lintegral_indicator ml,setLIntegral_const,one_mul]
  exact (inverse_bound (reg y) ml (sub y)).trans (mul_le_mul_right (cost y) _)

end
end NewtonI.Descent


