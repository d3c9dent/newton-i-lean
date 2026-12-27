import NewtonI.Rates.Paper
import NewtonI.Energy.Proposition

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Rates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8192
open scoped NewtonI.Descent
open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open NewtonI.Tree
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B T b κ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {I : Initial} {ht : 0 < T} {hT : T ≤ I.T₀}

open CoulombR3.Section3.Stop (Decay)
open SimpleGraph
open Physical.Prefix
set_option linter.unusedSectionVars false
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




open NewtonI.Run (Draw setting)
variable {x : State A.n} {d : Draw I ht hT ch Mp C₀ C D n}

theorem label_rate (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀) (he : 0 < ε) :
    ∃ L δ : ℝ, 0 ≤ L ∧ 0 < δ ∧ (I.ref ht hT).LabelRate I.μ ε L δ := by
  obtain ⟨_,_,_,_,L,δ,l,p,v⟩ := p_rates I ht hT he
  refine ⟨L,δ,l,p,NewtonBackground.labelRate_of_events _ _ ?_⟩
  filter_upwards [v] with n s
  obtain ⟨d,_,m,h⟩ := s
  have e := d.size
  have g : ∀ hn : 0 < d.A.n, ∃ S : Set (State d.A.n),
      (product I.μ d.A.n).real Sᶜ ≤ polynomial L δ d.A.n ∧
      ∀ x ∈ S, x ∈ domain (I.ref ht hT).T ∧
        (I.ref ht hT).labelMean hn x ≤ errorLevel ε d.A.n := by
    intro hn
    refine ⟨success d,?_,fun x hx => ⟨(h _ hx).through,((h _ hx).labels hn).trans (h _ hx).strong⟩⟩
    exact m.trans_eq (congrArg (polynomial L δ) e.symm)
  rw [e] at g
  exact g

/-- No prior estimate on the surviving mass or on labelled paths is assumed. -/
theorem limits_and_tv (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (he : 0 < ε) (hu : ε < 1/12) :
    let F := I.ref ht hT
    ∃ L δ : ℝ, 0 ≤ L ∧ 0 < δ ∧
      (∀ᶠ n in atTop, ∀ hn : 0 < n,
        let G := I.limitEvent ht hT hn ε
        MeasurableSet G ∧ SymmetricEvent G ∧
        (I.iid n).real Gᶜ ≤ polynomial (I.limitCost ht hT L) (min δ ε) n ∧
        ∀ x ∈ G, x ∈ F.good hn (errorLevel ε n) ∧ F.transportBounds hn I.supportBound x ∧
          ∀ t ∈ Icc 0 T, F.energyError t x ≤ energyLevel ε n) ∧
      (∀ᶠ n in atTop, ∀ (hn : 0 < n) (k : ℕ), 1 ≤ k → ∀ hkn : k ≤ n,
        I.marginalTV hn hkn T ≤ polynomial L δ n + I.tvConst * Real.sqrt (k*eta ε n)) ∧
      (∀ k, (∀ r > 0, Tendsto (F.pathFailure I.μ k r) atTop (𝓝 0)) ∧
        Tendsto (F.pathSequence I.μ k) atTop (𝓝 (F.target k))) ∧
      (∀ (n k : ℕ), 2 ≤ n → 1 ≤ k → ∀ hkn : k ≤ n, ∀ hn : 0 < n,
        tv (I.pathLaw hn ht.le hkn) (F.referenceLaw k) = 1) := by
  obtain ⟨L,δ,l,p,v⟩ := label_rate I ht hT he
  exact ⟨L,δ,l,p,(I.proposition_limits ht hT he hu p v).2.2.2.2,
    I.proposition_tv ht hT he hu p v⟩


end
end NewtonI.Rates
