import NewtonI.Run.CycleGrid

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




open NewtonI.Seed (Numbers)
variable {X : Sample A.n → Trial A} {E : Set (Sample A.n)}

theorem remaining (s : VP.NewtonSolution a bg.T) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (C₀ : ℝ) (m : seedLimit bg ≤ Mp) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.D.B = s.base →
       ∀ (X : Sample A.n → Trial A) E C, Plain.Venue X E ch Mp C₀ C a →
        Plain.priorLaw A (E ∩ {x | Other (X x) bg}) ≤ ENNReal.ofReal (L*(n:ℝ)^(-7*seedTau bg)) := by
  obtain ⟨L₁,l₁,p₁⟩ := Speed.p_velocitytests s.base ch Mp C₀ s.ha
  obtain ⟨L₂,l₂,p₂⟩ := Retry.p_repeatloc s.base ch Mp C₀ s.ha
  obtain ⟨L₃,l₃,p₃⟩ := NewtonI.Interval.p_interval s ch Mp C₀ m
  obtain ⟨L₄,l₄,p₄⟩ := Duo.p_cycles s ch Mp C₀ m
  refine ⟨L₁+L₂+L₃+Fintype.card (Grid bg)*L₄,by positivity,?_⟩
  filter_upwards [p₁,p₂,p₃,p₄] with n u₁ u₂ u₃ u₄
  intro A hn eq X E C v
  have p := u₁ hn eq X E C v
  have q := u₂ hn eq X E C v
  have r := u₃ hn eq X E C v
  have t := cycle_union (u₄ hn eq X E C v)
  rw [add_mul,add_mul,add_mul,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_mono (classify v)).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add p q)) r)) t))

namespace Draw
variable (d : Draw I ht hT ch Mp C₀ C D n)

def failures := d.withSingles ∪ (d.E ∩ {x | Other (d.X x) bg})

lemma success (x : Sample d.A.n) (h : x ∉ d.failures) :
    x ∈ d.E ∧ Stop.Safe (d.X x) ch C₀ ∧ (d.X x).P.s = d.A.T := by
  obtain ⟨one,two⟩ := not_or.mp h
  obtain ⟨e,_,_,u⟩ := d.after_singles x one
  exact ⟨e,u.resolve_right (fun l => two ⟨e,l⟩)⟩

end Draw


end
end NewtonI.Run
