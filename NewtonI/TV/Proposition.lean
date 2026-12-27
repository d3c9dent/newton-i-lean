import NewtonI.TV.TimeLaw
import NewtonI.Laws.Singularity

/-!
# Proposition p:tv and Theorem A(ii) from the labelled part of p:rates

The hypothesis LabelRate refers only to the lifetime and L_N on the
original product space. It does not contain marginal or path-law bounds.
The exact finite-N singularity theorem does not use this hypothesis.
-/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192

def errorLevel (ε : ℝ) (n : ℕ) := (n:ℝ)^(-1+ε)
def eta (ε : ℝ) (n : ℕ) := (n:ℝ)^(-1/2+ε/2)
def polynomial (C d : ℝ) (n : ℕ) := C*(n:ℝ)^(-d)

theorem eta_props {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {n : ℕ} (hn : 0 < n) :
    0 < eta ε n ∧ eta ε n ≤ 1 ∧ 1 ≤ (n:ℝ)*eta ε n ∧ (eta ε n)^2 = errorLevel ε n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have h : 0 < (n:ℝ) := by positivity
  unfold eta errorLevel
  refine ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith),?_,?_⟩
  · rw [mul_comm,← Real.rpow_add_one h.ne']
    exact Real.one_le_rpow hn' (by linarith)
  · rw [← Real.rpow_mul_natCast h.le]
    congr 1
    push_cast
    ring

theorem polynomial_limit (C : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (polynomial C d) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => C * (n:ℝ)^(-d)) atTop (𝓝 0)
  simpa [comp_def] using
    (((tendsto_rpow_neg_atTop hd).comp tendsto_natCast_atTop_atTop).const_mul C)

theorem errorLevel_limit {ε : ℝ} (hε : ε < 1) :
    Tendsto (errorLevel ε) atTop (𝓝 0) := by
  unfold errorLevel
  rw [show (-1:ℝ)+ε = -(1-ε) by ring]
  exact (tendsto_rpow_neg_atTop (sub_pos.mpr hε)).comp tendsto_natCast_atTop_atTop

namespace NewtonBackground
variable (B : NewtonBackground) (P : Measure PhasePoint)

def LabelRate (ε C d : ℝ) : Prop :=
  ∀ᶠ n in atTop, B.loss P (errorLevel ε n) n ≤ polynomial C d n

theorem labelRate_of_events {ε C d : ℝ}
    (h : ∀ᶠ n in atTop, ∀ hn : 0 < n, ∃ A : Set (State n),
      (product P n).real Aᶜ ≤ polynomial C d n ∧
      ∀ x ∈ A, x ∈ domain B.T ∧ B.labelMean hn x ≤ errorLevel ε n)
    [IsProbabilityMeasure P] : B.LabelRate P ε C d := by
  filter_upwards [eventually_ge_atTop 1,h] with n hn he
  obtain ⟨A,hp,ha⟩ := he hn
  rw [loss,dite_eq_left (show 0 < n from hn)]
  exact (measureReal_mono (compl_subset_compl.mpr (show A ⊆ B.good hn (errorLevel ε n)
    from fun _ hx => ha _ hx))).trans hp

theorem labelRate_limit {ε C d : ℝ} (hd : 0 < d) (h : B.LabelRate P ε C d) :
    Tendsto (fun n => B.loss P (errorLevel ε n) n) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ h (polynomial_limit C hd)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [loss,dite_eq_left (show 0 < n from hn)]
  exact measureReal_nonneg

end NewtonBackground

namespace VP.Picard.Initial
variable (I : Initial) {T : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀)

def marginalTV {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (T : ℝ) :=
  ⨆ t : Icc (0:ℝ) T, tv (I.timeLaw hn t.property.1 hkn) (I.timeTarget t k)

theorem marginal_rate {ε C d : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hr : (I.ref ht hT).LabelRate I.μ ε C d) :
    ∀ᶠ n in atTop, ∀ (hn : 0 < n) (k : ℕ), 1 ≤ k → ∀ hkn : k ≤ n,
      I.marginalTV hn hkn T ≤ polynomial C d n + I.tvConst * Real.sqrt (k * eta ε n) := by
  filter_upwards [hr] with n h
  intro hn k hk hkn
  obtain ⟨hη,hη',hnη,he⟩ := eta_props hε hε' hn
  have : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,le_rfl,ht.le⟩⟩
  apply ciSup_le
  intro t
  apply (I.time_tv ht hT hn t.property hη hη' hnη hk hkn).trans
  rw [he]
  exact add_le_add h le_rfl

theorem proposition_tv {ε C d : ℝ} (hε : 0 < ε) (hε' : ε < 1/12) (hd : 0 < d)
    (hr : (I.ref ht hT).LabelRate I.μ ε C d) :
    (∀ᶠ n in atTop, ∀ (hn : 0 < n) (k : ℕ), 1 ≤ k → ∀ hkn : k ≤ n,
      I.marginalTV hn hkn T ≤ C*(n:ℝ)^(-d) + I.tvConst * Real.sqrt (k*(n:ℝ)^(-1/2+ε/2))) ∧
    (∀ k, (∀ r > 0, Tendsto ((I.ref ht hT).pathFailure I.μ k r) atTop (𝓝 0)) ∧
      Tendsto ((I.ref ht hT).pathSequence I.μ k) atTop (𝓝 ((I.ref ht hT).target k))) ∧
    (∀ (n k : ℕ), 2 ≤ n → 1 ≤ k → ∀ hkn : k ≤ n, ∀ hn : 0 < n,
      tv (I.pathLaw hn ht.le hkn) ((I.ref ht hT).referenceLaw k) = 1) := by
  have he : ε < 1 := by linarith
  exact ⟨I.marginal_rate ht hT hε he hr,
    I.path_convergence ht hT (Eventually.of_forall fun n => by unfold errorLevel; positivity)
      (errorLevel_limit he) ((I.ref ht hT).labelRate_limit I.μ hd hr),
    fun _ _ hn hk hkn _ => I.path_tv_one ht hT hn hk hkn⟩

end VP.Picard.Initial
end
end NewtonI
