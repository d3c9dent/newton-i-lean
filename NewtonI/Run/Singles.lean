import NewtonI.Singles.Paper
import NewtonI.Run.Paper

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


namespace Draw

variable (d : Draw I ht hT ch Mp C₀ C D n)

def withSingles := d.noise ∪ (d.E ∩ NewtonI.Singles.event d.X ch)

lemma after_singles (x : Sample d.A.n) (h : x ∉ d.withSingles) :
    x ∈ d.E ∧ (d.X x).rankClear (ranks bg err h₀) ch.c ch.B ∧ ¬ Singles (d.X x) ch ∧
      (Stop.Safe (d.X x) ch C₀ ∧ (d.X x).P.s = d.A.T ∨ Other (d.X x) bg) := by
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  obtain ⟨e,r,z⟩ := d.outside x h₁
  have s : ¬ Singles (d.X x) ch := fun v => h₂ ⟨e,v⟩
  exact ⟨e,r,s,z.imp_right fun y => y.resolve_left s⟩

end Draw

theorem p_singles_iid (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (he : 0 < err) (k Mp : ℕ) :
    let base := setting I ht hT k
    let η := Stop.totalError base err
    let hp := Stop.positive base he
    let C₀ := Descent.threshold (I.ref ht hT) base (dg base η)
    ∃ C D v : ℝ, ∃ ch : FixedChoice (base.withCost v) η hp,
    ∃ u : ℕ → ℝ≥0∞, Decay u ∧
      ∀ᶠ n : ℕ in atTop, ∃ d : Draw I ht hT ch Mp C₀ C D n,
        I.iid d.A.n d.withSingles ≤ u n ∧
        ∀ x ∉ d.withSingles, x ∈ d.E ∧
          (d.X x).rankClear (ranks (base.withCost v) η hp) ch.c ch.B ∧ ¬ Singles (d.X x) ch ∧
          (Stop.Safe (d.X x) ch C₀ ∧ (d.X x).P.s = d.A.T ∨ Other (d.X x) (base.withCost v)) := by
  intro base η hp C₀
  obtain ⟨C,D,v,ch,u,h,z⟩ := p_plain_iid I ht hT he k Mp
  obtain ⟨L,_,l⟩ := NewtonI.Singles.p_singles (I.ref ht hT) ch Mp C₀ T
  have p := df_pos (base.withCost v) hp
  refine ⟨C,D,v,ch,_,h.add (powerCost L (show 0 < df (base.withCost v) η/2 by positivity)),?_⟩
  filter_upwards [z,l] with n y q
  obtain ⟨d,c,_⟩ := y
  have r := q d.size d.field d.X d.E C d.chart.toVenue
  rw [d.law] at r
  exact ⟨d,(measure_union_le ..).trans (add_le_add c r),d.after_singles⟩

end
end NewtonI.Run
