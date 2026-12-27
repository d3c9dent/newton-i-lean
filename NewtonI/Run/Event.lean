import NewtonI.Run.Venue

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

open CoulombR3.Section3.Stop (Decay)
variable {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {F : NewtonBackground}

lemma cut {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Set Ω} {u v : ℝ≥0∞} {Q : Ω → Prop} {w : ℝ}
    (h : μ Uᶜ ≤ u) (k : μ Vᶜ ≤ v) (l : High μ w Q) :
    ∃ E, MeasurableSet E ∧ μ Eᶜ ≤ u + v + ENNReal.ofReal w ∧
      ∀ x ∈ E, x ∈ U ∧ x ∈ V ∧ Q x := by
  obtain ⟨S,me,p,r⟩ := l
  have d : μ Sᶜ ≤ ENNReal.ofReal w := by
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    rw [measureReal_compl me,probReal_univ]
    linarith
  let Z := Uᶜ ∪ Vᶜ ∪ Sᶜ
  refine ⟨(toMeasurable μ Z)ᶜ,(measurableSet_toMeasurable μ Z).compl,?_,?_⟩
  · rw [compl_compl,measure_toMeasurable]
    exact (measure_union_le ..).trans (add_le_add ((measure_union_le ..).trans (add_le_add h k)) d)
  · intro x hx
    have t : x ∉ Z := fun hx' => hx (subset_toMeasurable μ Z hx')
    simp only [Z,mem_union,mem_compl_iff,not_or,not_not] at t
    exact ⟨t.1.1,t.1.2,r _ t.2⟩

def openCost (ch : FixedChoice bg err h₀) (F : NewtonBackground) (L : ℝ) (n : ℕ) :=
  ENNReal.ofReal (L * (n:ℝ)^(-(3*kappa bg err/2))) + Start.fee F bg err ch.A₀ n +
    ENNReal.ofReal (Real.exp (-((n:ℝ)^gamma bg err)) + (n:ℝ)^(-(2:ℝ)))

lemma open_decay (ch : FixedChoice bg err h₀) (F : NewtonBackground) (L : ℝ) :
    Decay (openCost ch F L) :=
  ((powerCost L (by have := kappa_pos bg h₀; positivity : 0 < 3*kappa bg err/2)).add
    (start_decay F ch)).add ((Decay.exponential (gamma_pos bg h₀)).plus
      (Decay.unit (by norm_num : (0:ℝ) < 2)))

theorem event (p : Stop.Timed F ch Mp C₀ a C D A.n) (μ : Measure (Sample A.n))
    [IsProbabilityMeasure μ] (law : Start.iid F (Fin A.n) = μ)
    {L : ℝ} (h : μ.real (Stop.baseSet A)ᶜ ≤ L * (A.n:ℝ)^(-(3*kappa bg err/2)))
    (acc : High μ (Real.exp (-((A.n:ℝ)^gamma bg err))) (Stop.Accurate A ch C))
    (fan : High μ ((A.n:ℝ)^(-(2:ℝ))) (fun x =>
      ∀ P : Trial A, P.q = qChoice bg err h₀ → P.P.x = x → P.Stopped →
      FanExtendedTree P.w P.ws (P.N^(2:ℝ)) → Fan.Bound P.w (fanM bg))) :
    ∃ E, MeasurableSet E ∧ μ Eᶜ ≤ openCost ch F L A.n ∧ ∀ x ∈ E, Event A ch C F x := by
  have e := ENNReal.ofReal_le_ofReal h
  rw [ofReal_measureReal] at e
  have w := p.start
  rw [law] at w
  obtain ⟨E,m,b,r⟩ := cut e w (acc.inter fan)
  exact ⟨E,m,b,fun x hx => ⟨(r x hx).1,(r x hx).2.1,(r x hx).2.2.1,(r x hx).2.2.2⟩⟩

end
end NewtonI.Run
