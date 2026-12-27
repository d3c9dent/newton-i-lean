import NewtonI.Transport.Uniform
import NewtonI.Binary.Sample
import NewtonI.TV.Proposition

/-! The W₂ assertions of p:limits. All auxiliary randomness is the
original product sample. There is one common Borel event for all times. -/
open Set Function MeasureTheory Filter
open scoped Classical ENNReal
open CoulombR3.Section1
namespace NewtonI.VP.Picard.Initial
open Transport Particles
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3500
variable (I : Initial) {T ε C d : ℝ} {n : ℕ} (ht : 0 < T) (hT : T ≤ I.T₀) (hn : 0 < n)

def transportEvent := I.valid n ∩ meshGood hn I.μ I.supportBound

lemma transport_meas : MeasurableSet (I.transportEvent hn) :=
  (I.valid_meas n).inter (mesh_meas hn I.μ I.supportBound)
lemma transport_symm : SymmetricEvent (I.transportEvent hn) :=
  (I.valid_symm n).inter (mesh_symm hn I.μ I.supportBound)
lemma transport_prob : (I.iid n).real (I.transportEvent hn)ᶜ ≤ polynomial 16 (1/3) n := by
  have h₁ : I.iid n (I.transportEvent hn)ᶜ ≤ I.iid n (meshGood hn I.μ I.supportBound)ᶜ := by
    apply measure_mono_ae
    filter_upwards [I.ae_valid n] with x hx hbad using fun h => hbad ⟨hx,h⟩
  rw [polynomial,← width_sq]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) h₁).trans (mesh_probability hn I.μ I.supportBound)

lemma ae_support : ∀ᵐ y ∂I.μ, ‖y‖ ≤ I.supportBound := by
  filter_upwards [I.ae_positive] with y hy using I.supportBound_le hy.ne'

theorem initial_transport {x : State n} (hx : x ∈ I.transportEvent hn) :
    ∃ q : Joint (labels hn) I.μ, Integrable (initialCost x) q.P ∧
      (∫ z, initialCost x z ∂q.P) ≤ planConstant I.supportBound * width n^2 :=
  initial_plan hn (le_add_of_nonneg_right (abs_nonneg _)) I.ae_support
    (fun i => I.supportBound_le (hx.1.2 i).ne') hx.2

theorem empirical_bounds (he : ε < 1/12) {x : State n} (hx : x ∈ I.transportEvent hn)
    (hg : x ∈ (I.ref ht hT).good hn (errorLevel ε n)) :
    (I.ref ht hT).transportBounds hn I.supportBound x := by
  obtain ⟨q,hi,hq⟩ := I.initial_transport hn hx
  have hh : I.μ = phaseDensity ((I.ref ht hT).f 0) :=
    congrArg phaseDensity (I.background_zero ht hT).symm
  have hu : errorLevel ε n ≤ width n^2 := by
    rw [errorLevel,width_sq]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  exact (I.ref ht hT).uniform (le_add_of_nonneg_right (abs_nonneg _)) hh q hi hq ⟨hg.1,hg.2.trans hu⟩

theorem empirical_rates (he : ε < 1/12) (hr : (I.ref ht hT).LabelRate I.μ ε C d) :
    ∀ᶠ n in atTop, ∀ hn : 0 < n, ∃ A : Set (State n),
      MeasurableSet A ∧ SymmetricEvent A ∧
      (I.iid n).real Aᶜ ≤ polynomial C d n + polynomial 16 (1/3) n ∧
      ∀ x ∈ A, x ∈ (I.ref ht hT).good hn (errorLevel ε n) ∧
        (I.ref ht hT).transportBounds hn I.supportBound x := by
  let B := I.ref ht hT
  filter_upwards [hr] with n h
  intro hn
  rw [NewtonBackground.loss,dite_eq_left hn] at h
  refine ⟨B.good hn (errorLevel ε n) ∩ I.transportEvent hn,
    (B.measurable_good hn _).inter (I.transport_meas hn),
    (B.symmetric_good hn _).inter (I.transport_symm hn),?_,
    fun x hx => ⟨hx.1,I.empirical_bounds ht hT hn he hx.2 hx.1⟩⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (add_le_add h (I.transport_prob hn))

end
end NewtonI.VP.Picard.Initial
