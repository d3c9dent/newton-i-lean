import NewtonI.Run.Launch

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

structure Draw (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C D : ℝ) (n : ℕ) where
  A : Cover.Family
  size : A.n = n
  field : A.D.B = I.ref ht hT
  price : Stop.Timed (I.ref ht hT) ch Mp C₀ T C D A.n
  X : Sample A.n → Trial A
  E : Set (Sample A.n)
  chart : StoppedFamily X E ch Mp C₀ C T
  cost : I.iid A.n Eᶜ ≤ openCost ch (I.ref ht hT) (I.firstCost ht hT) A.n

theorem draw (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (k : ℕ) (v : ℝ) (he : 0 < err)
    (ch : FixedChoice ((setting I ht hT k).withCost v) err he)
    (w : ∀ᶠ n in atTop, Stop.Timed (I.ref ht hT) ch Mp C₀ T C D n) :
    ∀ᶠ n in atTop, Nonempty (Draw I ht hT ch Mp C₀ C D n) := by
  let bg := (setting I ht hT k).withCost v
  have tube := w.exists.choose_spec.tube
  have p := kappa_pos bg he
  have q := scale_cut bg he
  have d := open_decay ch (I.ref ht hT) (I.firstCost ht hT)
  have f := Count.p_fan.{0} bg (I.background ht hT) rfl rfl he tube
  let S : VP.NewtonSolution T bg.T := (I.positiveData ht hT).solution
  filter_upwards [w,scale_conditions p (by linarith),Plain.allow ch T tube,
    Coarse.install ch C₀ S,f,d.limit.eventually (gt_mem_nhds zero_lt_one)] with n t h allow u y z
  obtain ⟨hn,hb,hs⟩ := h
  let A := I.family ht hT hn hb hs
  have m : Matches bg A A.n := setting_match (k:=k) hn hb hs v
  have hf := y A m rfl rfl (I.sample ht hT n)
  obtain ⟨X,E,g,r⟩ := launch I ht hT t m rfl rfl (bound_base I ht hT hn p q hb hs)
    z ⟨S,rfl,u⟩ allow hf
  exact ⟨⟨A,rfl,rfl,t,X,E,g,r⟩⟩

end
end NewtonI.Run
