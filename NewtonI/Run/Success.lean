import NewtonI.Run.Remaining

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




/-- All stops are absent up to and including T, outside one exceptional set in the
original product probability space. The exceptional set is charged by outer measure. -/
theorem success_iid (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (he : 0 < err) (k : ℕ) :
    let base := setting I ht hT k
    let η := Stop.totalError base err
    let hp := Stop.positive base he
    let Mp := seedLimit base
    let C₀ := Descent.threshold (I.ref ht hT) base (dg base η)
    ∃ C D v : ℝ, ∃ ch : FixedChoice (base.withCost v) η hp,
    ∃ u : ℕ → ℝ≥0∞, Decay u ∧
      ∀ᶠ n : ℕ in atTop, ∃ d : Draw I ht hT ch Mp C₀ C D n,
        I.iid d.A.n d.failures ≤ u n := by
  intro base η hp Mp C₀
  obtain ⟨C,D,v,ch,u,h,z⟩ := p_singles_iid I ht hT he k Mp
  let bg := base.withCost v
  let s : VP.NewtonSolution T bg.T := (I.positiveData ht hT).solution
  have m : seedLimit bg ≤ Mp := le_rfl
  obtain ⟨L,_,l⟩ := remaining s ch Mp C₀ m
  have p : 0 < 7*seedTau bg := mul_pos (by norm_num) (seedTau_pos bg)
  have q := powerCost L p
  simp only [← neg_mul] at q
  refine ⟨C,D,v,ch,_,h.add q,?_⟩
  filter_upwards [z,l] with n y a
  obtain ⟨d,c,_⟩ := y
  have r := a d.size d.field d.X d.E C d.chart.toVenue
  rw [d.law] at r
  exact ⟨d,(measure_union_le ..).trans (add_le_add c r)⟩


end
end NewtonI.Run
