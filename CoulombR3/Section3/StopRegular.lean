import CoulombR3.Section3.StopPair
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

structure Track (B : ExtendedBackground) (A : ℝ) (P : GroupSystem n) : Prop extends Physical P where
  size3 : 3 ≤ n
  time : P.t₁ ≤ B.T
  pos : 0 < A

namespace Track
variable (l : Track B A P)
include l
lemma three : 3 ≤ P.N := by rw [l.size]; exact_mod_cast l.size3

lemma bill (e : LocalEdge P) :
    Pins.weight B A e = weight B A e :=
  P.pulseWeightMeasure_real_univ _ _ l.zero e.property.2
    (regular e l.zero le_rfl).pos B.hT B.hTbar l.pos l.three l.time

lemma stamp_data (f : Sym2 (Fin n) → LocalEdge P) :
    (∀ e j, 0 ≤ stamps B A f e j) ∧ (∀ e, ∑ j, stamps B A f e j = Section3.total B A f e) := by
  have eq := l.size
  refine ⟨fun e j => P.blockWeight_nonneg B.hT l.pos (by rw [eq]; exact_mod_cast l.size3)
    (regular (f e) l.zero le_rfl).pos l.nn (j.val+1),?_⟩
  intro e
  unfold Section3.total weight GroupSystem.totalWeight
  rw [eq]
  apply Finset.sum_bij (fun j _ => j.val+1)
  · intro j _; exact Finset.mem_Icc.mpr ⟨by omega,j.isLt⟩
  · intro i _ j _ h; exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨x,y⟩ := Finset.mem_Icc.mp hj
    exact ⟨⟨j-1,by omega⟩,Finset.mem_univ _,Nat.sub_add_cancel x⟩
  · intros; rfl

lemma total_nonneg (f : Sym2 (Fin n) → LocalEdge P) (e) :
    0 ≤ Section3.total B A f e :=
  (show 0 ≤ Pins.weight B A (f e) from measureReal_nonneg).trans_eq (l.bill _)

lemma old : 1 ≤ (n:ℝ) := by
  have t := l.size3
  exact_mod_cast (by omega : 1 ≤ n)

end Track

def treeSize (r : Coordinates.Range) := max (302*m0) (max 2 (bulkK0 r.β))
lemma Tree_N (r : Coordinates.Range) : 302*m0 ≤ treeSize r := le_max_left ..
lemma Tree_E (r : Coordinates.Range) : 2 ≤ treeSize r := (le_max_left ..).trans (le_max_right ..)
lemma Tree_B (r : Coordinates.Range) : bulkK0 r.β ≤ treeSize r := (le_max_right ..).trans (le_max_right ..)

end
end CoulombR3.Section3.Stop
