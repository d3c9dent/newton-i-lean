import NewtonI.Stop.Charges
import NewtonI.Stop.Trip

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open Pair Weights Passage FirstEquality
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {q : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}

variable (b : Known R q α₀)
namespace Known
include b

attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

open Sync

omit b in
lemma proof {v : Prop} {p : X → ℝ → v → Prop}
    (a : ∀ h, Trip (fun x t => p x t h)) : Trip (fun x t => ∃ h, p x t h) := by
  by_cases h : v
  · exact (a h).congr fun _ _ => by simp [h]
  exact (Trip.constant False).congr fun _ _ => by simp [h]

lemma loopPrice (S : Finset (PairId A.n)) (h : S.Nonempty) :
    Measurable (fun x => cycleSpan (R x).eventQ S h * cycleMinWeight (R x).eventW S h) := by
  have a := Finset.measurable_sup' h (f:=fun e x => (R x).eventQ e (3/4))
    (fun e _ => b.labelQ e (3/4))
  have d := Finset.measurable_sup' (α:=ℝᵒᵈ) h (f:=fun e x => (R x).eventQ e (1/4))
    (fun e _ => b.labelQ e (1/4))
  have g := Finset.measurable_sup' (α:=ℝᵒᵈ) h (f:=fun e x => (R x).eventW e) (fun e _ => b.labelW e)
  convert (a.sub d).mul g using 1
  funext x
  change _ = ((S.sup' h (fun e y => (R y).eventQ e (3/4))) x -
    (S.inf' h (fun e y => (R y).eventQ e (1/4))) x) * (S.inf' h (fun e y => (R y).eventW e)) x
  rw [Finset.sup'_apply,Finset.inf'_apply,Finset.inf'_apply]
  rfl

lemma high (e : PairId A.n) (c : ℝ) :
    Trip (fun x t => (A.n:ℝ)^c ≤ ((R x).earlier t).eventW e) :=
  Trip.le (fun _ => continuous_const) (fun x => (R x).c_weight ((R x).label e))
    (fun _ => measurable_const) (fun t => (b.earlier (measurable_const (a:=t))).labelW e)

lemma cycle (k : ℕ) (a d : ℝ) : Detect (fun x t => ¬ CycleHit ((R x).earlier t) k a d) := by
  change Trip (fun x t => Test (· ≤ ·) ⊤ ((R x).earlier t).eventQ
    ((R x).earlier t).eventW k ((A.n:ℝ)^(-a)) ((A.n:ℝ)^d) ((A.n:ℝ)^(-2*a)))
  unfold Test
  refine Trip.witness fun S => Trip.withFact fun _ => proof fun h => Trip.and
    (Trip.le (fun _ => continuous_const) ?_ (fun _ => measurable_const)
      (fun t => (b.earlier (measurable_const (a:=t))).loopPrice S h)) ?_
  · intro x
    let v := fun e p => (R x).c_quantile ((R x).label e) p
    exact ((Continuous.finset_sup'_apply
      (f:=fun e s => ((R x).earlier s).eventQ e (3/4)) h (fun e _ => v e _)).sub
      (Continuous.finset_inf'_apply
        (f:=fun e s => ((R x).earlier s).eventQ e (1/4)) h (fun e _ => v e _))).mul
      (Continuous.finset_inf'_apply (f:=fun e s => ((R x).earlier s).eventW e) h
        (fun e _ => (R x).c_weight ((R x).label e)))
  refine Trip.or (Trip.withFact fun _ => Trip.all fun e => Trip.given fun _ => b.high e d)
    (Trip.witness fun H => Trip.withFact fun _ => Trip.withFact fun _ => Trip.withFact fun _ =>
      Trip.withFact fun _ => Trip.all fun e => Trip.given fun _ => b.high e (-a))
end Known

end
end NewtonI.Stop


