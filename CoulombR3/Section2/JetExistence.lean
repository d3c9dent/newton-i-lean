import CoulombR3.Section2.JetVector
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

open Jet Box
variable {p : PhasePoint → ℝ} {R L T M C : ℝ}

theorem iterates_good (a : Seed p R L) (hk : K R L*T ≤ 1/2) (hp : Good M p)
    (hl : L ≤ C) (hm : M ≤ C) (hc : cost 2 M ≤ C)
    (hw : cost 2 (vC C R)*T ≤ 1) (n : ℕ) :
    ∀ t ∈ Icc 0 T, Good C (iter a hk n t) := by
  induction n with
  | zero => exact fun _ _ => Jet.mono hp hm
  | succ n ih =>
    intro t ht
    let h : Box R L T (iter a hk n) := (a.seq hk n).property
    have hg := flow_good h ht hk hw (fun r hr => velocity h hl ih hr) 0
      ⟨le_rfl,ht.1.trans ht.2⟩
    have eq : iter a hk (n+1) t = p ∘ (fun x => (h.flow ht).atPhase x 0) := by
      funext x
      change p (h.back t x) = _
      rw [h.back_eq ht]; rfl
    rw [eq]
    exact good ((Jet.compose hg hp).mono hc)

theorem local_classical {p : PhasePoint → ℝ} (hs : HasCompactSupport p)
    (hc : ContDiff ℝ ∞ p) (hn : ∀ z, 0 ≤ p z) (hp : IsProbabilityMeasure (phaseDensity p)) :
    ∃ T : ℝ, 0 < T ∧ ∃ P : ClassicalDensity T, P.f 0 = p ∧
      ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ ∃ B : PositiveData s s, B.f = P.f ∧ B.E = selfField P.f := by
  obtain ⟨M,j⟩ := Jet.initial hs hc
  obtain ⟨R,L,a⟩ := seed_of_smooth hs (hc.of_le (by simp))
  let C := max L (max M (cost 2 M))
  let W := cost 2 (vC C R)
  let T := min ((1/2)/K R L) (1/(|W|+1))
  have hp' := kp R L
  have ht : 0 < T := by unfold T; positivity
  have hk : K R L*T ≤ 1/2 := by rw [mul_comm]; exact (le_div_iff₀ hp').mp (min_le_left ..)
  have hw : W*T ≤ 1 := by
    have h : T*(|W|+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self W) ht.le]
  have H := iterates_good a hk j (C := C) (le_max_left ..) (le_max_of_le_right (le_max_left ..))
    (le_max_of_le_right (le_max_right ..)) hw
  refine ⟨T,ht,classic_of_iterates a hk ht hn hp ?_ (A := C)
    (zero_le_one.trans (a.l.trans (le_max_left ..))) ?_⟩
  · intro n
    obtain ⟨h1,h2⟩ := joints (H n) (a.seq hk n).property.cont ht.le
    unfold Good at H
    exact ⟨fun t he z => ((H n t he).df z).differentiableAt,h1,
      fun t he z => ((H n t he).dd z).differentiableAt,h2⟩
  · unfold Good at H
    exact fun n t he => (H n t he).lip
end
end CoulombR3.Section2.Background.Picard
