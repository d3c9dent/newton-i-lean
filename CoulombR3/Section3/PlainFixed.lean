import CoulombR3.Section3.PlainForce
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

def Fixed (e : (x : X) → LocalEdge (P x)) :=
  ∃ i j : Fin n, (∀ x, (e x).left = i) ∧ (∀ x, (e x).right = j)

lemma Fixed.pull (u : Fixed e) (f : Y → X) : Fixed (P:=P ∘ f) (fun x => e (f x)) :=
  let ⟨i,j,l,r⟩ := u
  ⟨i,j,fun _ => l _,fun _ => r _⟩

lemma fixed_label (hn : 3 ≤ n) (c : ∀ x : X, (P x).cls = fun _ => 0)
    (nj : ¬j.IsDiag) : Fixed (fun x => labels hn (c x) j) := by
  induction j using Sym2.inductionOn with
  | _ i j =>
    let f := fun x => labels hn (c x) s(i,j)
    have z (x : X) : (f x).left < (f x).right := (f x).property.1
    have p (x : X) : (f x).left = min i j ∧ (f x).right = max i j := by
      rcases Sym2.eq_iff.mp (labels_spec hn (c x) _ nj) with ⟨a,b⟩|⟨a,b⟩
      · have t := z x
        change (f x).left = i at a
        change (f x).right = j at b
        rw [a,b] at t ⊢
        exact ⟨(min_eq_left t.le).symm,(max_eq_right t.le).symm⟩
      · have t := z x
        change (f x).left = j at a
        change (f x).right = i at b
        rw [a,b] at t ⊢
        exact ⟨(min_eq_right t.le).symm,(max_eq_left t.le).symm⟩
    exact ⟨_,_,fun x => (p x).1,fun x => (p x).2⟩

lemma fixed_edge {H : Full n} (hn : 3 ≤ n) (c : ∀ x : X, (P x).cls = fun _ => 0)
    (m : j ∈ H.edgeSet) : Fixed (fun x => labels hn (c x) j) :=
  fixed_label hn c (SimpleGraph.not_isDiag_of_mem_edgeSet ⊤ (H.edgeSet_subset m))

namespace Paths
variable (h : Paths B P)
include h

lemma scale_init (u : Fixed e) : Measurable fun x => (e x).initialScale := by
  obtain ⟨i,j,l,r⟩ := u
  simp only [LocalEdge.initialScale,l,r]
  exact h.scale i j measurable_const (fun x => ⟨le_rfl,h.nn x⟩)

lemma initial_band (u : Fixed e) : Measurable fun x =>
    (P x).pulseInitialWindow (e x).left (e x).right B.Tbar := by
  obtain ⟨i,j,l,r⟩ := u
  simp only [l,r]
  exact h.pulse i j

lemma tau (u : Fixed e) : Measurable fun x => earliest (e x) := by
  obtain ⟨i,j,l,r⟩ := u
  simp only [earliest,l,r]
  exact h.first i j

lemma tau_mem (e : (x : X) → LocalEdge (P x)) (x : X) :
    earliest (e x) ∈ Icc 0 (P x).t₁ :=
  (firstMin_spec (h.nn x) (h.length (e x).left (e x).right x)).1.1

lemma at_tau (u : Fixed e) : Measurable fun x =>
    (P x).r (e x).left (e x).right (earliest (e x)) := by
  have g := h.tau u
  obtain ⟨i,j,l,r⟩ := u
  simp only [l,r]
  exact h.dist i j g (h.tau_mem e)
end Paths

end
end CoulombR3.Section3.FirstEquality
