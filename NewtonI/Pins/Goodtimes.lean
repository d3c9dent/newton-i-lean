import NewtonI.Pins.Resample
import NewtonI.Pins.Newtime
import NewtonI.Parameters.Main

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000

open Trial Cover Pair Weights Particles Prefix Passage CoulombR3.Section2
open CoulombR3.Section3 CoulombR3.Section3.Pins Timing
open scoped Classical

/-- Exact pin selection at the simultaneous parameters `B`, `c`, `A₀`.
Both the ordinary rank-tight branch and the tilted seed branch retain
`selectionZ / 2`. -/
lemma simultaneous_pins_selection (bg : Background) {err C9 CdaggerD : ℝ}
    (herr : 0 < err) (hC9 : 1 ≤ C9) (hCd : 2 ≤ CdaggerD) :
    ∃ ch : FixedChoice bg err herr,
      ch.c < selectionCut29 (eps bg err) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
        ∀ R : Trial A, R.q = qChoice bg err herr →
        R.rankControl (ranks bg err herr) ch.c ch.B →
        R.Stopped → R.traceSize →
        ∀ (D : (Complete A.n).Subgraph) (a s : ℕ → ℝ),
        R.Cases (ranks bg err herr) ch.c ch.B (alpha bg) (k1 bg err) D a s →
        ∀ (M₀ : ℕ) (Q : (Complete A.n).Subgraph → PairId A.n → Set ℝ),
        (∀ H ∈ underlying
            (Witness (ranks bg err herr).K (ranks bg err herr).g
              (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
              (eps bg err) ch.c ch.B (R.marked (ranks bg err herr).ν) R.eventW
              (R.paperWeight (ranks bg err herr) ch.c ch.B) D s),
          Windows H R.eventμ A.T R.N M₀ (pairException R (d2 bg)) (Q H)) →
        selectionZ (R.marked (ranks bg err herr).ν) D (ranks bg err herr).r a
            (R.paperWeight (ranks bg err herr) ch.c ch.B) / 2 ≤
          ∑ H ∈ underlying
              (Witness (ranks bg err herr).K (ranks bg err herr).g
                (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
                (eps bg err) ch.c ch.B (R.marked (ranks bg err herr).ν)
                R.eventW (R.paperWeight (ranks bg err herr) ch.c ch.B) D s),
            retainedCost (R.marked (ranks bg err herr).ν) a
                (R.N ^ (ranks bg err herr).ζ) R.eventW H *
              (timeProduct R.eventμ H).real
                (admissible H A.T R.P.sample ch.B M₀
                  (pairException R (d2 bg)) (Q H)) := by
  obtain ⟨ch, _⟩ := simultaneous_selection bg herr hC9 hCd
  refine ⟨ch, ch.hCut, ?_⟩
  filter_upwards [ch.hPins, pairException_mass_uniform bg herr] with n hsel hmass
  intro A hnA hm R hq hctrl hs ht D a s cases M₀ Q hwin
  have hmE := hmass hnA hm R hq hs ht
  refine hsel hnA R hctrl (pairException R (d2 bg)) ?_ hmE.1 hmE.2.2.1
    D a s cases M₀ Q hwin
  intro e _ t ht
  exact hmE.2.1 e t ht

end
end NewtonI.Physical
