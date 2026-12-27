import NewtonI.Run.Initial
import NewtonI.Plain.Paper
import NewtonI.Stop.Common
import NewtonI.Count.Fan
import NewtonI.Binary.Exclusions
import NewtonI.Cover.Proposition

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

def setting (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀) (k : ℕ) : Physical.Background where
  T := T
  H := I.H
  M := I.supportBound
  E := (I.ref ht hT).Emax
  Rcov := (I.positiveData ht hT).solution.C
  L0 := (I.ref ht hT).L0
  hT := ht
  hTshort := hT.trans_lt I.T_small
  hH := I.H_pos.le
  hM := le_add_of_nonneg_right (abs_nonneg _)
  hE := (I.ref ht hT).hEmax
  hRcov := (I.positiveData ht hT).solution.pos
  hL0 := positive_cost (I.onTime hT)
  hquad := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hT 2) I.H_pos.le).trans I.quadratic_time
  extraTrees := k

lemma setting_match (hn : 0 < n) (hb : 2 ≤ b) (hs : Pair.scale n*b < 1) (v : ℝ) :
    Matches ((setting I ht hT k).withCost v) (I.family ht hT hn hb hs) n :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

lemma law_id (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀) (n : ℕ) :
    Start.iid (I.ref ht hT) (Fin n) = I.iid n := by
  change Measure.pi (fun _ : Fin n => phaseDensity ((I.background ht hT).f 0)) = _
  rw [I.background_zero]
  rfl

lemma first_base (hn : 0 < n) (hb : 2 ≤ b) (hs : Pair.scale n*b < 1) :
    I.firstGood ht hT hn (by linarith : 0 < b) ⊆ Stop.baseSet (I.family ht hT hn hb hs) := by
  intro z hz
  exact ⟨fun i => I.supportBound_le (hz.1.2.1.2 i).ne',hz.1.1,hz.2,
    (I.lemma_binarytube ht hT hn hb hs).2 z hz.1.2⟩

lemma scale_cut (bg : Physical.Background) (he : 0 < err) :
    kappa bg err ≤ 2/27 := by
  linarith [kappa_cf bg he, cf_tenth bg he]

end
end NewtonI.Run
