import CoulombR3.Section3.StopAssemble
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal
variable {P : GroupSystem n} {r : Coordinates.Range} {B : ExtendedBackground}
  {A D₀ Z : ℝ} {H : Full n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
  {f : Sym2 (Fin n) → LocalEdge P} {M₀ : ℕ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat
variable {p : LocalTestParams} {y : State n}

open PrefixMass
variable {s t : ℝ} {e : LocalEdge P}

open TreeVolume
variable {b β γ c : ℝ}

variable {u v : ∀ n : ℕ, State n → Prop}

def Rare (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ)
    (M₀ : ℕ) (U : ∀ {n : ℕ}, {P : GroupSystem n} → (hn : 3 ≤ n) →
      P.cls = (fun _ => 0) → Prop) :=
  ∀ E : ∀ n : ℕ, Set (State n),
    (∀ᶠ n : ℕ in atTop, ∃ w : Observation r B A D Z M₀ n,
      ∀ y ∈ E n, ∃ z : w.S, z.val = y ∧ U w.hn (w.hc z)) →
    Decay (fun n => samples B (Fin n) (E n))

lemma Rare.limit {U : ∀ {n : ℕ}, {P : GroupSystem n} → (hn : 3 ≤ n) →
    P.cls = (fun _ => 0) → Prop} (q : Rare r B A D₀ Z M₀ U) (E : ∀ n : ℕ, Set (State n))
    (h : ∀ᶠ n : ℕ in atTop, ∃ w : Observation r B A D₀ Z M₀ n,
      ∀ y ∈ E n, ∃ z : w.S, z.val = y ∧ U w.hn (w.hc z)) :
    Tendsto (fun n => samples B (Fin n) (E n)) atTop (𝓝 0) :=
  (q E h).limit

lemma no_equality (h : PlainBound r B A D₀ Z M₀) :
    Rare r B A D₀ Z M₀ (fun hn hc => equal r B A D₀ Z hn hc) := by
  intro E g
  apply plain_decay h
  filter_upwards [g] with n z
  obtain ⟨w,m⟩ := z
  refine ⟨w,?_⟩
  intro y a
  obtain ⟨q,v,k,i,l⟩ := m y a
  exact mem_iUnion₂.mpr ⟨k,i,q,v,l⟩

def Witness (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ) (M₀ : ℕ)
    (y : State n) :=
  ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    StopData r B A D Z M₀ y hn hc ∧ ¬ equal r B A D Z hn hc

def Whole (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ)
    (M₀ : ℕ) (y : State n) :=
  ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    IsOrbit B y B.T P ∧ Prepared r B A D Z M₀ hn hc

theorem use_rare {U : ∀ {n : ℕ}, {P : GroupSystem n} → (hn : 3 ≤ n) →
    P.cls = (fun _ => 0) → Prop} (q : Rare r B A D₀ Z M₀ U)
    (h : High B u) (pr : ∀ᶠ n : ℕ in atTop, ∃ w : Observation r B A D₀ Z M₀ n,
      ∀ y, u n y → ∃ z : w.S, z.val = y ∧ (¬U w.hn (w.hc z) → (v n y))) : High B v := by
  have a := q (fun n => {y | u n y ∧ ¬ v n y}) 
    (by
      filter_upwards [pr] with n hw
      obtain ⟨w,l⟩ := hw
      refine ⟨w,?_⟩
      intro y g
      obtain ⟨z,e,f⟩ := l y g.1
      exact ⟨z,e,by_contra fun d => g.2 (f d)⟩)
  have b : High B (fun n y => ¬(u n y ∧ ¬ v n y)) := by
    unfold High; simp only [not_not]; exact a
  exact (h.both b).mono (Eventually.of_forall fun n y j => by_contra fun e => j.2 ⟨j.1,e⟩)

end
end CoulombR3.Section3.Stop
