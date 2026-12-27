import NewtonI.Descent.Aggregate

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

open Physical Trial Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t : ℝ}
open Timing SimpleGraph CoulombR3.Section3.Coordinates
open NewtonI.Coordinates
variable {S : Finset (Edge A.n)} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {Q D T : S → ℝ} {I : NewtonBackground}

/-- Proposition p:aggregate. The exponent is fixed before the cutoff,
which is itself arbitrary above the displayed threshold. The bad set is
a union over actual histories reaching equality, and its outer measure
is bounded under the original i.i.d. law. -/
theorem p_aggregate (I : NewtonBackground) (bg : Background) (he : 0 < err) (Mp : ℕ) :
    let η := pinErr bg (capError bg err)
    let hp := pinErr_pos bg (capError_pos bg he)
    η ≤ err ∧ 0 < dg bg η ∧
      ∀ C₀ ≥ threshold I bg (dg bg η),
        ∃ ch : FixedChoice bg η hp, ∀ n ≥ ch.N0,
          Tuned bg ch Mp C₀ n ∧
          ∀ A : Cover.Family, A.n = n → Matches bg A A.n →
            product I.seedLaw A.n (atLimit A ch C₀) ≤
              2 * ENNReal.ofReal ((A.n:ℝ)^(-dg bg η/4)) := by
  intro η hp
  have dg0 := dg_pos bg hp
  refine ⟨(pinErr_le bg _).trans (min_le_left _ _),dg0,?_⟩
  intro C₀ hc
  obtain ⟨ch,go⟩ := choose_fixed bg he Mp ((threshold_le I bg _).trans hc)
  have dp : 0 ≤ span (dg bg η) := by unfold span; linarith
  have w : ∀ᶠ n : ℕ in atTop, ch.N0 ≤ n ∧ 1 ≤ Real.log n ∧
      SparseWindow bg (span (dg bg η)) (pinParam bg 0).chi n :=
    (eventually_ge_atTop _).and (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)).and (sparse_window bg dp))
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 w
  let ch' : FixedChoice bg η hp := {ch with N0 := N₀}
  refine ⟨ch',fun n hn => ?_⟩
  obtain ⟨reach,log,sw⟩ := hN n hn
  have facts : Tuned bg ch' Mp C₀ n := by
    obtain ⟨a,b,c,d,e,f,g,i,j⟩ := go n reach
    exact ⟨a,b,c,d,e,f,g,i,j⟩
  refine ⟨facts,?_⟩
  intro A eq hm
  subst n
  exact aggregate_bound I facts hm log sw hc
end
end NewtonI.Descent
