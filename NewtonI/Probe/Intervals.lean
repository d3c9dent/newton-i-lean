import NewtonI.Probe.Sample
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeIntervals.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

noncomputable def pullWindows (B : NewtonBackground) {N : ℕ}
    (X X' : ℝ → R3) (Y U : Fin N → ℝ → R3) (R s C : ℝ) : Prop :=
  ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b-a ≤ probeH N →
    ∀ J' : Set ℝ, Ioo a b ⊆ J' → J' ⊆ Icc a b →
    ((probeHits X X' Y U R J').card : ℝ) ≤ C * (N : ℝ) * R ^ 2 * probeH N ∧
    (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (Y j) (U j) R J' 2) ≤
      C * probeH N ∧
    (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (Y j) (U j) R J' 3) ≤
      C * probeLog N * probeH N ∧
    ‖(N : ℝ)⁻¹ • (∑ j : Fin N, pullIntegral X X' (Y j) (U j) R J')
        - ∫ t in J', B.E t (X t)‖ ≤ C * R * probeLog N * probeH N


theorem pullWindows_of_closed {B : NewtonBackground} {N : ℕ}
    {X V : ℝ → R3} {Y U : Fin N → ℝ → R3} {R s C : ℝ}
    (h : pullWindow B X V Y U R s C) : pullWindows B X V Y U R s C := by
  intro a b ha hab hb hlen J hlo hhi
  obtain ⟨cnt,h2,h3,hf⟩ := h (Icc a b) ⟨a,b,ha,hab,hb,hlen,rfl⟩
  have sub : probeHits X V Y U R J ⊆ probeHits X V Y U R (Icc a b) := by
    intro i hi
    simp only [probeHits,Finset.mem_filter] at hi ⊢
    obtain ⟨hu,t,ht,hit⟩ := hi
    exact ⟨hu,t,hhi ht,hit⟩
  have eq : J =ᵐ[volume] Icc a b := by
    filter_upwards [show Ioo a b =ᵐ[volume] Icc a b from Ioo_ae_eq_Icc] with t ht
    exact ⟨fun h => hhi h,fun h => hlo (ht.mpr h)⟩
  have cut (D : Set ℝ) : volume.restrict (J ∩ D) = volume.restrict (Icc a b ∩ D) :=
    Measure.restrict_congr_set (eq.inter (Eventually.of_forall fun _ => Iff.rfl))
  refine ⟨le_trans (Nat.cast_le.mpr (Finset.card_le_card sub)) cnt,?_⟩
  simp only [probeSingularIntegral,probeRawIntegral,pullIntegral,cut,Measure.restrict_congr_set eq]
  exact ⟨h2,h3,hf⟩

end NewtonI
