import NewtonI.Stop.Schedule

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

open NewtonI.Coordinates Descent
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
variable {F : NewtonBackground}


variable (p : Timed F ch Mp C₀ a C D A.n) (m : Matches bg A A.n)
    (scale : A.b = (qChoice bg err h₀).b A.n)
include p m scale in
theorem observe :
    ∃ R : baseSet A → Trial A, Known R (qChoice bg err h₀) (clocks ch p.pos) ∧
      ∀ x, (R x).P.x = x.val ∧ Ends (R x) ch C₀ := by
  have s : (qChoice bg err h₀).Ready A.T A.H A.M A.D.B.L0 (clocks ch p.pos)
      (Prefix.profilePower A) A.p A.n := by
    rw [Prefix.profilePower,matches_profile m,matches_tube m,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.2.2]
    exact p.ready
  obtain ⟨R,v,h⟩ := horizon (fun x : baseSet A => x.val) measurable_subtypeVal
    (fun x => x.property) scale s
  obtain ⟨S,w,j⟩ := first v (fun x => (h x).2) ch p.nodes.cut
  exact ⟨S,w,fun x => ⟨(j x).1.trans (h x).1,(j x).2⟩⟩

include p m in
theorem classify {P : Trial A} (q : P.q = qChoice bg err h₀) (w : P.P.a.A₀ = ch.A₀)
    (j : Ends P ch C₀) (st : P.P.x ∈ Start.Admitted F bg err ch.A₀ A.n)
    (ok : Accurate A ch C P.P.x) :
    0 < P.P.s ∧ Usable P ch C₀ C ∧
      (Safe P ch C₀ ∧ P.P.s = A.T ∨ ¬ NoGraph P ch ∨ Mid P ∨
        P.P.x ∈ Descent.atLimit A ch C₀ ∨ P.P.x ∈ FastMass A bg h₀) := by
  obtain ⟨o,u,h⟩ := j.use p.toPrices m st q w ok (p.endRank rfl P)
  refine ⟨o,u,?_⟩
  by_cases g : Safe P ch C₀
  · exact .inl ⟨g,h g⟩
  refine .inr (alternatives u p.nodes.cut p.gap ?_ g)
  rw [Trial.weightSize,q,m.2.2.1,m.2.2.2.1]
  exact p.weights

include p m scale in
/-- The same observation map is used for all possible tied tests.
Its definition does not require a measurable witness for graph selection. -/
theorem common_stopping :
    ∃ R : baseSet A → Trial A, Known R (qChoice bg err h₀) (clocks ch p.pos) ∧
      ∀ x, (R x).P.x = x.val ∧ Ends (R x) ch C₀ ∧
        (x.val ∈ Start.Admitted F bg err ch.A₀ A.n → Accurate A ch C x.val →
          0 < (R x).P.s ∧ Usable (R x) ch C₀ C ∧
          (Safe (R x) ch C₀ ∧ (R x).P.s = A.T ∨ ¬ NoGraph (R x) ch ∨ Mid (R x) ∨
            x.val ∈ Descent.atLimit A ch C₀ ∨ x.val ∈ FastMass A bg h₀)) := by
  obtain ⟨R,b,w⟩ := observe p m scale
  refine ⟨R,b,fun x => ⟨(w x).1,(w x).2,?_⟩⟩
  rw [← (w x).1]
  exact classify p m (b.settings x) (congrArg Arc.Parameters.A₀ (b.params x)) (w x).2

end
end NewtonI.Stop


