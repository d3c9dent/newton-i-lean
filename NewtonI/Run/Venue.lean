import NewtonI.Run.Setting
import NewtonI.Run.Decay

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

structure Event (A : Cover.Family) (ch : FixedChoice bg err h₀) (C : ℝ)
    (F : NewtonBackground) (x : Sample A.n) : Prop where
  base : x ∈ Stop.baseSet A
  admission : x ∈ Start.Admitted F bg err ch.A₀ A.n
  probes : Stop.Accurate A ch C x
  fans : ∀ P : Trial A, P.q = qChoice bg err h₀ → P.P.x = x → P.Stopped →
    FanExtendedTree P.w P.ws (P.N^(2:ℝ)) → Fan.Bound P.w (fanM bg)

structure StoppedFamily (X : Sample A.n → Trial A) (E : Set (Sample A.n))
    (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a : ℝ) : Prop
    extends Plain.Venue X E ch Mp C₀ C a where
  ends : ∀ y ∈ E, Stop.Ends (X y) ch C₀
  live : ∀ y ∈ E, 0 < (X y).P.s
  result : ∀ y ∈ E, Stop.Safe (X y) ch C₀ ∧ (X y).P.s = A.T ∨
    ¬ Stop.NoGraph (X y) ch ∨ Stop.Mid (X y) ∨ y ∈ Descent.atLimit A ch C₀ ∨
      y ∈ Stop.FastMass A bg h₀

theorem extend (p : Stop.Timed F ch Mp C₀ a C D A.n) (m : Matches bg A A.n)
    (scale : A.b = (qChoice bg err h₀).b A.n)
    (stage : ∃ S : VP.NewtonSolution a bg.T, A.D.B = S.base ∧ Nonempty (Coarse.Installed ch C₀ S A.n))
    (allow : Plain.Allow ch a A.n)
    (z : E.Nonempty) (me : MeasurableSet E) (u : ∀ x ∈ E, Event A ch C F x) :
    ∃ X, StoppedFamily (A:=A) X E ch Mp C₀ C a := by
  obtain ⟨R,b,k⟩ := Stop.common_stopping p m scale
  obtain ⟨y,hy⟩ := z
  let v : Stop.baseSet A := ⟨y,(u y hy).base⟩
  let f : Sample A.n → Stop.baseSet A := fun x =>
    if h : x ∈ Stop.baseSet A then ⟨x,h⟩ else v
  have mf : Measurable f := measurable_id.dite (measurable_const (a:=v)) (Stop.base_meas A)
  have fx (x) (hx : x ∈ E) : (f x).val = x := by simp only [f,dite_eq_left (u x hx).base]
  have init (x) (hx : x ∈ E) := (k (f x)).1.trans (fx x hx)
  have available (x) (hx : x ∈ E) := (k (f x)).2.2
    (by rw [fx x hx]; exact (u x hx).admission) (by rw [fx x hx]; exact (u x hx).probes)
  have prior (x) (hx : x ∈ E) := (available x hx).2.1
  refine ⟨fun x => R (f x),⟨⟨⟨me,⟨_,b.comp mf⟩,p.nodes.toTuned,m,init,prior,?_,?_⟩,
    p.nodes,stage,allow,scale⟩,fun x _ => (k (f x)).2.1,fun x hx => (available x hx).1,?_⟩⟩
  · intro x _; rw [b.params]; rfl
  · exact fun x hx => (u x hx).fans _ (b.settings _) (init x hx) (prior x hx).stop (prior x hx).fanTree
  · intro x hx
    have s := (available x hx).2.2
    rw [fx x hx] at s
    exact s

end
end NewtonI.Run

