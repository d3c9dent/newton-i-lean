import NewtonI.Run.Event

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Run
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 2000000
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

variable {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {F : NewtonBackground}

lemma nonempty {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} {u : ℝ≥0∞} (v : μ Eᶜ ≤ u) (p : u < 1) : E.Nonempty := by
  by_contra! h
  simp [h] at v
  exact p.not_ge v

lemma launch (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (p : Stop.Timed (I.ref ht hT) ch Mp C₀ a C D A.n)
    (m : Matches bg A A.n) (scale : A.b = (qChoice bg err h₀).b A.n)
    (hF : A.D.B = I.ref ht hT)
    (hb : (I.iid A.n).real (Stop.baseSet A)ᶜ ≤
      I.firstCost ht hT * (A.n:ℝ)^(-(3*kappa bg err/2)))
    (cheap : openCost ch (I.ref ht hT) (I.firstCost ht hT) A.n < 1)
    (stage : ∃ S : VP.NewtonSolution a bg.T, A.D.B = S.base ∧ Nonempty (Coarse.Installed ch C₀ S A.n))
    (allow : Plain.Allow ch a A.n)
    (fan : High (I.iid A.n) ((A.n:ℝ)^(-(2:ℝ)))
      (Fan.Works (B:=I.background ht hT) A (I.sample ht hT A.n) (qChoice bg err h₀) (fanM bg))) :
    ∃ X E, StoppedFamily (A:=A) X E ch Mp C₀ C a ∧
      I.iid A.n Eᶜ ≤ openCost ch (I.ref ht hT) (I.firstCost ht hT) A.n := by
  have probes : High (I.iid A.n) (Real.exp (-((A.n:ℝ)^gamma bg err))) (Stop.Accurate A ch C) := by
    have u := Stop.accurate p.toPrices m hF scale (Ω:=Sample A.n)
    rw [hF] at u
    exact u (I.sample ht hT A.n)
  obtain ⟨E,me,r,d⟩ := event p (I.iid A.n) (law_id I ht hT A.n) hb probes
    (fan.mono (fun x t P a b c d => t P a (congrFun b) c d))
  obtain ⟨X,w⟩ := extend p m scale stage allow (nonempty r cheap) me d
  exact ⟨X,E,w,r⟩

lemma bound_base (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (hn : 0 < n) (p : 0 < κ) (q : κ ≤ 2/27)
    (hb : 2 ≤ (n:ℝ)^κ) (hs : Pair.scale n * (n:ℝ)^κ < 1) :
    (I.iid n).real (Stop.baseSet (I.family ht hT hn hb hs))ᶜ ≤
      I.firstCost ht hT * (n:ℝ)^(-(3*κ/2)) := by
  exact (measureReal_mono (compl_subset_compl.mpr (first_base hn hb hs))).trans
    (I.first_rate ht hT hn p q hb hs)

end
end NewtonI.Run

