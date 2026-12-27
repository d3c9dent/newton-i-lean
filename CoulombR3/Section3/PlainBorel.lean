import CoulombR3.Section3.PlainQuantile
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Pins
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a b : X → ℝ} {f : X → ℝ → ℝ}

open Section2.Particles Diagonal Orbit TreeVolume Repeat
variable {P : X → GroupSystem n} {B : ExtendedBackground} {U : Calibration}
  {p : LocalTestParams} {A d : ℝ} {t : X → ℝ} {j : Sym2 (Fin n)}

variable {e : (x : X) → LocalEdge (P x)}

def Known (p : X → Prop) : Prop := MeasurableSet {x | p x}

namespace Known
variable {s l : X → Prop} {J : Type} [Countable J]

lemma const (c : Prop) : Known (fun _ : X => c) := by
  by_cases k : c <;> simp [Known,k]

lemma comp (u : Known s) {g : Y → X} (v : Measurable g) : Known fun y => s (g y) :=
  v u

lemma congr (u : Known s) (v : ∀ x, s x ↔ l x) : Known l :=
  (show s = l from funext (fun x => propext (v x))) ▸ u

lemma both (u : Known s) (v : Known l) : Known fun x => s x ∧ l x :=
  MeasurableSet.inter u v
lemma either (u : Known s) (v : Known l) : Known fun x => s x ∨ l x :=
  MeasurableSet.union u v
lemma neg (u : Known s) : Known fun x => ¬s x := MeasurableSet.compl u
lemma imp (u : Known s) (v : Known l) : Known fun x => s x → l x :=
  (u.neg.either v).congr (fun _ => or_iff_not_imp_left.trans (by simp))
lemma iff (u : Known s) (v : Known l) : Known fun x => s x ↔ l x :=
  ((u.imp v).both (v.imp u)).congr fun _ => iff_iff_implies_and_implies.symm
lemma all {f : J → X → Prop} (h : ∀ i, Known (f i)) : Known fun x => ∀ i, f i x := by
  unfold Known; rw [ofPred_forall]; exact MeasurableSet.iInter h
lemma some {f : J → X → Prop} (h : ∀ i, Known (f i)) : Known fun x => ∃ i, f i x := by
  unfold Known; rw [ofPred_exists]; exact MeasurableSet.iUnion h
lemma each {c : J → Prop} {f : J → X → Prop}
    (h : ∀ i, c i → Known (f i)) : Known fun x => ∀ i, c i → f i x :=
  all (fun i => by by_cases t : c i
                   · exact (const _).imp (h i t)
                   simp only [t,false_implies]; exact const _)
lemma take {c : J → Prop} {f : J → X → Prop}
    (h : ∀ i, c i → Known (f i)) : Known fun x => ∃ i, c i ∧ f i x :=
  some (fun i => by by_cases t : c i
                    · exact (const _).both (h i t)
                    simp only [t,false_and]; exact const _)
lemma le (u : Measurable a) (v : Measurable b) : Known fun x => a x ≤ b x := measurableSet_le u v
lemma lt (u : Measurable a) (v : Measurable b) : Known fun x => a x < b x := measurableSet_lt u v
lemma eq (u : Measurable a) (v : Measurable b) : Known fun x => a x = b x := measurableSet_eq_fun u v

lemma branch (u : Known s) {g f : X → Set ℝ} (l : Known fun x => t x ∈ g x)
    (r : Known fun x => t x ∈ f x) [DecidablePred s] :
    Known fun x => t x ∈ if s x then g x else f x :=
  ((u.both l).either (u.neg.both r)).congr fun x => by by_cases h : s x <;> simp [h]

end Known

end
end CoulombR3.Section3.FirstEquality
