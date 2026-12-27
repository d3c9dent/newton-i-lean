import CoulombR3.Section3.SpeedLocal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

abbrev Mark := ∀ {n : ℕ} {P : GroupSystem n}, 3 ≤ n → P.cls = (fun _ => 0) → Prop

variable {X Y Z₀ : Mark}

lemma rare_mono (a : Stop.Rare r B A D₀ Z M₀ X)
    (sub : ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0},
      Prepared r B A D₀ Z M₀ hn hc → Y hn hc → X hn hc) :
    Stop.Rare r B A D₀ Z M₀ Y := by
  intro E g
  apply a
  filter_upwards [sub,g] with n s h
  obtain ⟨O,p⟩ := h
  refine ⟨O,?_⟩
  intro y m
  obtain ⟨z,e,q⟩ := p y m
  exact ⟨z,e,s (O.good z) q⟩

lemma rare_split (a : Stop.Rare r B A D₀ Z M₀ X) (b : Stop.Rare r B A D₀ Z M₀ Y)
    (sub : ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0},
      Prepared r B A D₀ Z M₀ hn hc → Z₀ hn hc → X hn hc ∨ Y hn hc) :
    Stop.Rare r B A D₀ Z M₀ Z₀ := by
  intro E g
  let R n (O : Observation r B A D₀ Z M₀ n) :=
    ∀ y ∈ E n, ∃ z : O.S, z.val = y ∧ Z₀ O.hn (O.hc z)
  let U (X : Mark) (n : ℕ) := if h : ∃ O, R n O then
    {y | ∃ z : h.choose.S, z.val = y ∧ X h.choose.hn (h.choose.hc z)} else ∅
  have use (X : Mark) (q : Stop.Rare r B A D₀ Z M₀ X) :
      Stop.Decay (fun n => samples B (Fin n) (U X n)) := by
    apply q
    filter_upwards [g] with n h
    have p : ∃ O, R n O := h
    exact ⟨p.choose,fun y m => by unfold U at m;rw [dite_eq_left p] at m;exact m⟩
  have s := (use X a).add (use Y b)
  refine s.mono ?_
  filter_upwards [g,sub] with n h p
  have w : ∃ O, R n O := h
  refine le_trans (measure_mono ?_) (measure_union_le (U X n) (U Y n))
  intro y m
  obtain ⟨z,e,q⟩ := w.choose_spec y m
  simp only [U,dite_eq_left w,mem_union,mem_ofPred_eq]
  exact (p (w.choose.good z) q).imp (fun g => ⟨z,e,g⟩) (fun g => ⟨z,e,g⟩)

end
end CoulombR3.Section3.VelocityTest
