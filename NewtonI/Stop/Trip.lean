import NewtonI.Stop.Detect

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

open FirstEquality
variable {X Y I : Type} [MeasurableSpace X] [TopologicalSpace Y]
  {p q : X → Y → Prop} {f g : X → Y → ℝ}

def Trip (p : X → Y → Prop) := Detect (fun x y => ¬ p x y)
namespace Trip

theorem congr (a : Trip p) (h : ∀ x y, p x y ↔ q x y) : Trip q :=
  Detect.congr a fun x y => not_congr (h x y)

theorem fixed {v : X → Prop} (h : MeasurableSet {x | v x}) :
    Trip (fun x (_ : Y) => v x) := Detect.fixed (v:=fun x => ¬ v x) h.compl

theorem constant (v : Prop) : Trip (fun (_ : X) (_ : Y) => v) := Detect.constant (¬ v)

theorem le (cf : ∀ x, Continuous (f x)) (cg : ∀ x, Continuous (g x))
    (mf : ∀ y, Measurable (fun x => f x y)) (mg : ∀ y, Measurable (fun x => g x y)) :
    Trip (fun x y => f x y ≤ g x y) :=
  (Detect.lt cg cf mg mf).congr fun _ _ => not_le.symm

theorem and (a : Trip p) (b : Trip q) : Trip (fun x y => p x y ∧ q x y) :=
  (Detect.or a b).congr fun _ _ => by tauto

theorem or (a : Trip p) (b : Trip q) : Trip (fun x y => p x y ∨ q x y) :=
  (Detect.and a b).congr fun _ _ => by tauto

theorem withFact {v : Prop} (a : v → Trip p) : Trip (fun x y => v ∧ p x y) := by
  by_cases h : v
  · exact (a h).congr fun _ _ => by simp [h]
  exact (constant False).congr fun _ _ => by simp [h]

theorem given {v : Prop} (a : v → Trip p) : Trip (fun x y => v → p x y) := by
  by_cases h : v
  · exact (a h).congr fun _ _ => by simp [h]
  exact (constant True).congr fun _ _ => by simp [h]

theorem witness [Finite I] {r : X → Y → I → Prop}
    (a : ∀ i, Trip (fun x y => r x y i)) :
    Trip (fun x y => ∃ i, r x y i) :=
  (Detect.all (r:=fun x y i => ¬ r x y i) a).congr (fun _ _ => not_exists.symm)

theorem onSet {r : X → Y → I → Prop} (s : Finset I)
    (a : ∀ i ∈ s, Trip (fun x y => r x y i)) :
    Trip (fun x y => ∃ i ∈ s, r x y i) :=
  (Detect.each (r:=fun x y i => ¬ r x y i) s a).congr (fun _ _ => by simp)

theorem all [Finite I] {r : X → Y → I → Prop}
    (a : ∀ i, Trip (fun x y => r x y i)) :
    Trip (fun x y => ∀ i, r x y i) := by
  let := Fintype.ofFinite I
  suffices z : ∀ s : Finset I, Trip (fun x y => ∀ i ∈ s, r x y i) from
    (z Finset.univ).congr (fun _ _ => by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (constant True).congr fun _ _ => by simp
  | @insert i s _ ih => exact ((a i).and ih).congr fun _ _ => by simp

theorem interval {a b : ℝ} {r : X → Y → ℝ → Prop} (ab : a ≤ b)
    (h : Trip (fun x (y : Y × ℝ) => r x y.1 y.2)) :
    Trip (fun x y => ∃ s ∈ Icc a b, r x y s) :=
  (Detect.interval (r:=fun x y z => ¬ r x y z) ab h).congr fun _ _ => by simp
end Trip

end
end NewtonI.Stop
