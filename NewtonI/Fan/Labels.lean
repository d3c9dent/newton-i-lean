import NewtonI.Fan.Walk

/-! Newton-I §3.5. Adapted from the Fan proofs in CoulombR3.Section2.
The new tests use Newtonian characteristics, with the shared FanWalk and FanCandidate. -/
open Set MeasureTheory ProbabilityTheory NewtonI
open scoped BigOperators Classical ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
set_option maxHeartbeats 3600000
set_option maxRecDepth 4200

namespace FanWalk
noncomputable def pull_orderedHitTest {N : ℕ} (W : FanWalk N) (B : NewtonBackground)
    (s b : ℝ) (left right : ℝ → PhasePoint) : Set (Fin (W.nEdge - 1) → PhasePoint) :=
  (fun z l => z (W.orderedLabels.symm l)) ⁻¹' W.pull_hitTest B s b left right

/-- The law of the internal phase points of an actual walk is the product law
used by the path estimates. -/
theorem pull_ordered_sample_law {N : ℕ} (W : FanWalk N) {Ω : Type*} [MeasurableSpace Ω]
    {B : NewtonBackground} (S : NewtonSample B N Ω) :
    Measure.map (fun ω i => S.Z (W.orderedLabels i).1 ω) S.P =
      Measure.pi (fun _ : Fin (W.nEdge - 1) => phaseDensity (B.f 0)) := by
  have h := S.hZ_iIndep.precomp
    (g := fun i => (W.orderedLabels i).1) (Subtype.val_injective.comp W.orderedLabels.injective)
  exact (h.map_fun_eq_pi_map (fun i => (S.hZ_meas (W.orderedLabels i).1).aemeasurable)).trans
    (congrArg Measure.pi (funext fun i => S.hZ_law (W.orderedLabels i).1))

/-- Exact equality between the probability used in `hpath` and the hit
event on a product of the initial phase laws. -/
theorem pull_hitTest_prob_eq_ordered {N : ℕ} (W : FanWalk N) {Ω : Type*} [MeasurableSpace Ω]
    {B : NewtonBackground} (S : NewtonSample B N Ω)
    {s b : ℝ} (hs₀ : 0 ≤ s) (hsT : s ≤ B.T)
    {left right : ℝ → PhasePoint} (hl : ContinuousOn left (Icc 0 s))
    (hr : ContinuousOn right (Icc 0 s)) :
    S.P.real ((fun ω (l : W.sampleLabels) => S.Z l.1 ω) ⁻¹' W.pull_hitTest B s b left right) =
      (Measure.pi (fun _ : Fin (W.nEdge - 1) => phaseDensity (B.f 0))).real
        (W.pull_orderedHitTest B s b left right) := by
  let f (ω : Ω) (i : Fin (W.nEdge - 1)) := S.Z (W.orderedLabels i).1 ω
  have hf : Measurable f := Measurable.of_eval fun i => S.hZ_meas (W.orderedLabels i).1
  have hpre : Measurable (fun (z : Fin (W.nEdge - 1) → PhasePoint) (l : W.sampleLabels) =>
    z (W.orderedLabels.symm l)) := Measurable.of_eval fun l =>
      measurable_pi_apply (W.orderedLabels.symm l)
  have hordered : MeasurableSet (W.pull_orderedHitTest B s b left right) :=
    (W.pull_measurableSet_hitTest B hs₀ hsT hl hr).preimage hpre
  have heq : (fun ω (l : W.sampleLabels) => S.Z l.1 ω) ⁻¹' W.pull_hitTest B s b left right =
      f ⁻¹' W.pull_orderedHitTest B s b left right := by
    ext ω
    change (fun l : W.sampleLabels => S.Z l.1 ω) ∈ W.pull_hitTest B s b left right ↔
      (fun l : W.sampleLabels => f ω (W.orderedLabels.symm l)) ∈ W.pull_hitTest B s b left right
    simp only [f, Equiv.apply_symm_apply]
  rw [heq, Measure.real, Measure.real, ← W.pull_ordered_sample_law S, Measure.map_apply hf hordered]

end FanWalk

theorem pull_fan_ordered_expectation_bound (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ (N : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {B : NewtonBackground}
      (S : NewtonSample B N Ω) {s : ℝ} (_hs₀ : 0 ≤ s) (_hsT : s ≤ B.T)
      {left right : ℝ → PhasePoint} (_hl : ContinuousOn left (Icc 0 s))
      (_hr : ContinuousOn right (Icc 0 s)) (valid : FanCandidate N → Prop),
      (∀ a, valid a →
        (Measure.pi (fun _ : Fin (a.walk.nEdge - 1) => phaseDensity (B.f 0))).real
          (a.walk.pull_orderedHitTest B s (fanScale N) left right) ≤
          C * fanScale N ^ (2 * (a.walk.nEdge - 1)) *
            ((N : ℝ) ^ (-(1 / 50 : ℝ)) + fanScale N * (N : ℝ) ^ (6 / 50 : ℝ))) →
      (∑ a : FanCandidate N, S.P.real
        ((fun ω (l : a.walk.sampleLabels) => S.Z l.1 ω) ⁻¹'
          (if valid a then a.walk.pull_hitTest B s (fanScale N) left right else ∅))) ≤
        (N : ℝ) ^ (-(1 / 80 : ℝ)) := by
  obtain ⟨N₀, hN₀, hsum⟩ := fan_candidate_expectation_bound C hC
  refine ⟨N₀, hN₀, fun N hN Ω _ B S s hs₀ hsT left right hl hr valid hp => ?_⟩
  refine hsum N hN _ fun a => ?_
  by_cases ha : valid a
  · rw [ite_eq_left ha, a.walk.pull_hitTest_prob_eq_ordered S hs₀ hsT hl hr]
    exact hp a ha
  · rw [ite_eq_right ha, preimage_empty, measureReal_empty]
    have hb : 0 ≤ fanScale N := by unfold fanScale; positivity
    have hNpos : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    positivity

end CoulombR3.Section2
