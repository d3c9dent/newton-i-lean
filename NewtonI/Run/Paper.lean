import NewtonI.Run.Noise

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

/-- The ordinary rank estimate, with initial, aggregate and slow-depth exclusions already paid.
Only the other named first equalities can remain on the resulting event. -/
theorem p_plain_iid (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (he : 0 < err) (k Mp : ℕ) :
    let base := setting I ht hT k
    let η := Stop.totalError base err
    let hp := Stop.positive base he
    let C₀ := Descent.threshold (I.ref ht hT) base (dg base η)
    ∃ C D v : ℝ, ∃ ch : FixedChoice (base.withCost v) η hp,
    ∃ u : ℕ → ℝ≥0∞, Decay u ∧
      ∀ᶠ n : ℕ in atTop, ∃ d : Draw I ht hT ch Mp C₀ C D n,
        I.iid d.A.n d.noise ≤ u n ∧
        ∀ x ∉ d.noise, x ∈ d.E ∧
          (d.X x).rankClear (ranks (base.withCost v) η hp) ch.c ch.B ∧
          (Stop.Safe (d.X x) ch C₀ ∧ (d.X x).P.s = d.A.T ∨
            Singles (d.X x) ch ∨ Other (d.X x) (base.withCost v)) := by
  intro base η hp C₀
  obtain ⟨C,D,v,ch,h⟩ := Stop.common_prices (I.ref ht hT) base he Mp ht
  obtain ⟨L,_,p⟩ := Plain.p_plain (I.ref ht hT) ch Mp C₀ T
  refine ⟨C,D,v,ch,_,noRank_decay I ht hT ch L,?_⟩
  filter_upwards [draw I ht hT k v hp ch h,p] with n dn hn
  obtain ⟨d⟩ := dn
  exact ⟨d,d.payment L (hn d.size d.field d.X d.E C d.chart.toVenue),d.outside⟩

end
end NewtonI.Run
