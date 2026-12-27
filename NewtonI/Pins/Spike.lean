import NewtonI.Pins.Exact
import NewtonI.Speed.Peak
import NewtonI.Secant.Trace
import NewtonI.Outreach.Boost
import NewtonI.Bulk.Uniform

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t : ℝ}

/-- Speed threshold used in `l:goodtimes`. It sits above the regular
velocity bound, so an excess can come only from a spike window. -/
def Csp : ℝ := 2 * R.Cvel + 2

lemma Csp_pos : 0 < R.Csp := by
  have := R.vel_pos
  unfold Csp
  linarith

def spikeWindow (f : Edge A.n) : Set ℝ :=
  {t | |t - R.G.τ f| ≤ R.N⁻¹}

lemma spikeWindow_meas (f : Edge A.n) : MeasurableSet (R.spikeWindow f) :=
  measurableSet_le ((measurable_id.sub_const _).abs) measurable_const

lemma spikeWindow_length (f : Edge A.n) :
    volume.real (R.spikeWindow f ∩ Icc (-(R.G.path e).d) R.P.s) ≤ 2 * R.N⁻¹ := by
  have hsub : R.spikeWindow f ∩ Icc (-(R.G.path e).d) R.P.s ⊆
      Icc (R.G.τ f - R.N⁻¹) (R.G.τ f + R.N⁻¹) := by
    intro t ht
    have := ht.1
    simp only [spikeWindow, mem_ofPred, mem_Icc] at this ⊢
    constructor <;> linarith [abs_le.1 this]
  have hle : volume.real (R.spikeWindow f ∩ Icc (-(R.G.path e).d) R.P.s) ≤
      volume.real (Icc (R.G.τ f - R.N⁻¹) (R.G.τ f + R.N⁻¹)) :=
    measureReal_mono hsub measure_Icc_lt_top.ne
  refine hle.trans ?_
  rw [Real.volume_real_Icc]
  have hdiff : R.G.τ f + R.N⁻¹ - (R.G.τ f - R.N⁻¹) = 2 * R.N⁻¹ := by ring
  rw [hdiff]
  have hnn : 0 ≤ 2 * R.N⁻¹ := by
    have := R.nn
    positivity
  rw [max_eq_left hnn]

/-- On the positive prefix, a relative speed above `Csp` forces one endpoint
into the spike window of an incident deep passage. -/
lemma speed_excess (s : R.Stopped) (l : R.light) (ht : t ∈ R.P.J)
    (hv : R.Csp < ‖R.P.v e.l e.r t‖) :
    (∃ f, f.touch e.l ∧ R.deep f ∧ R.N ^ (-R.q.c) ≤ R.G.Q f ∧ t ∈ R.spikeWindow f) ∨
    (∃ f, f.touch e.r ∧ R.deep f ∧ R.N ^ (-R.q.c) ≤ R.G.Q f ∧ t ∈ R.spikeWindow f) := by
  have hsum : R.Csp < ‖R.P.V e.l t‖ + ‖R.P.V e.r t‖ :=
    hv.trans_le (norm_sub_le _ _)
  have hone : R.Cvel < ‖R.P.V e.l t‖ ∨ R.Cvel < ‖R.P.V e.r t‖ := by
    by_contra h
    push Not at h
    have : ‖R.P.V e.l t‖ + ‖R.P.V e.r t‖ ≤ 2 * R.Cvel := by linarith
    unfold Csp at hsum
    linarith
  have pick (i : Fin A.n) (hi : R.Cvel < ‖R.P.V i t‖) :
      ∃ f, f.touch i ∧ R.deep f ∧ R.N ^ (-R.q.c) ≤ R.G.Q f ∧ t ∈ R.spikeWindow f := by
    rcases R.spike s l i with hcalm | ⟨f, hf, hd, hq, _, hwin⟩
    · exact (not_lt_of_ge (hcalm t ht) hi).elim
    · refine ⟨f, hf, hd, hq, ?_⟩
      by_contra hnot
      have hfar : R.N⁻¹ ≤ |t - R.G.τ f| := le_of_not_ge (fun hle => hnot hle)
      exact (not_lt_of_ge ((hwin t ht).1 hfar) hi).elim
  rcases hone with h | h
  · exact Or.inl (pick e.l h)
  · exact Or.inr (pick e.r h)

/-- A deep passage with `Q ≥ N^{-c}` has weight larger than `N^{7/10}`
once `N` is large. Thus a light edge cannot itself be the spike source. -/
lemma deep_weight_large (s : R.Stopped) (hd : R.deep f)
    (hq : R.N ^ (-R.q.c) ≤ R.G.Q f)
    (hN : boostC A * R.Z * R.N ^ (7 / 10 : ℝ) < R.N * (R.N ^ (-R.q.c)) ^ 2) :
    R.N ^ (7 / 10 : ℝ) < R.G.w f := by
  have hb := R.boosted_mass s hd
  have hQ : (R.N ^ (-R.q.c)) ^ 2 ≤ R.G.Q f ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg R.nn.le _) hq 2
  have hlow : R.N * (R.N ^ (-R.q.c)) ^ 2 ≤ boostC A * R.Z * R.G.w f :=
    (mul_le_mul_of_nonneg_left hQ R.nn.le).trans hb
  by_contra hle
  have : boostC A * R.Z * R.G.w f ≤ boostC A * R.Z * R.N ^ (7 / 10 : ℝ) :=
    mul_le_mul_of_nonneg_left (le_of_not_gt hle)
      (mul_nonneg (boost_pos A).le (R.G.path f).ZZ.le)
  linarith

lemma inv_trace (s : R.Stopped) (a : R.traceSize) (ht : t ∈ R.P.J) :
    R.invR e t ≤ A.b ^ 102 * (R.G.path e).due (R.G.w e) :=
  (R.any_trace s a e).inverse t ht

/-- Density of the raw measure on a positive time, bounded by the trace
inverse and the occupation density. -/
lemma raw_density_le (ht : t ∈ R.P.J) {U : ℝ}
    (hU : R.invR e t ≤ U) (hU0 : 0 ≤ U) :
    (R.G.path e).raw.f t ≤
      ((R.G.path e).ℓ⁻¹ * R.N⁻¹ * U ^ 2 +
        (1 + |Real.log ((R.G.path e).q t)|) ^ 2 / (R.G.path e).q t *
          (R.N⁻¹ * U ^ 3)) / R.Z := by
  have hr : 0 < (R.G.path e).r t := (R.G.path e).rad t ht
  have hinv : ((R.G.path e).r t)⁻¹ ≤ U := hU
  have hi : (R.G.path e).i t ≤ R.N⁻¹ * U ^ 2 := by
    unfold Pulse.i Pulse.m
    rw [← inv_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.2 hr.le) hinv 2) (inv_nonneg.2 R.nn.le)
  have hD : (R.G.path e).D t ≤ R.N⁻¹ * U ^ 3 := by
    unfold Pulse.D Pulse.m
    rw [← inv_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.2 hr.le) hinv 3) (inv_nonneg.2 R.nn.le)
  have hW : (R.G.path e).W t ≤
      (1 + |Real.log ((R.G.path e).q t)|) ^ 2 / (R.G.path e).q t *
        (R.N⁻¹ * U ^ 3) := by
    unfold Pulse.W
    exact mul_le_mul_of_nonneg_left hD
      (div_nonneg (sq_nonneg _) ((R.G.path e).qq ht).le)
  have hrate : (R.G.path e).rate t ≤
      (R.G.path e).ℓ⁻¹ * R.N⁻¹ * U ^ 2 +
        (1 + |Real.log ((R.G.path e).q t)|) ^ 2 / (R.G.path e).q t *
          (R.N⁻¹ * U ^ 3) := by
    unfold Pulse.rate
    refine add_le_add ?_ hW
    have := mul_le_mul_of_nonneg_left hi (inv_nonneg.2 (R.G.path e).length.le)
    convert this using 1
    ring
  change (R.G.path e).rate t / R.Z ≤ _
  exact div_le_div_of_nonneg_right hrate (R.G.path e).ZZ.le

/-- The occupation term in the raw density is controlled by `N^{1/3}`,
because the phase scale stays above `N^{-1/3}`. -/
lemma scale_inv_le (ht : t ∈ R.P.J) :
    ((R.G.path e).q t)⁻¹ ≤ R.N ^ ((1 : ℝ) / 3) := by
  have hq := (R.G.path e).scale_lower t ht
  have hS : Pair.scale A.n = R.N ^ (-(1 : ℝ) / 3) := by
    unfold Pair.scale
    rfl
  have hpos : 0 < (R.G.path e).q t := (R.G.path e).qq ht
  have : R.N ^ (-(1 : ℝ) / 3) ≤ (R.G.path e).q t := hS ▸ hq
  have := (inv_le_inv₀ hpos (Real.rpow_pos_of_pos R.nn _)).2 this
  rwa [← Real.rpow_neg R.nn.le, neg_div, neg_neg] at this

end
end NewtonI.Physical.Trial
