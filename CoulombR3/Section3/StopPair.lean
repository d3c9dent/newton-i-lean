import CoulombR3.Section3.StopArms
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

variable {u : Fin n → Fin n → ℝ} {v : Sym2 (Fin n) → ℝ}
  {i j : Fin n} {a b : Arm n} {s t : Finset (Arm n)}

lemma two_edges {R : ℝ} (w : Reads u v) (z : Trees v k R) (l : 2 ≤ k)
    (i j d : Fin n) (h : i ≠ j) (p : i ≠ d) (q : j ≠ d) :
    u i j * u j d ≤ R := by
  let a : Arm n := .inr (j,d)
  have m : IsArmFamily i {a} := by
    simp [IsArmFamily,a,Arm.ValidFrom,Arm.vertices,Arm.Distinct,h,p,q]
  have b := z _ (connected m) (ac_of_card (connected m) (arms_card m).1)
    ((arms_card m).2.trans (by simpa using l))
  rw [← arms_product m w,Finset.prod_singleton] at b
  exact b

lemma adjacent {R : ℝ} (w : Reads (bulkWeight P B.T A) v)
    (z : Trees v k R) (l : 2 ≤ k) (e f : LocalEdge P) (p : e.Adj f) :
    weight B A e * weight B A f ≤ R := by
  let u := bulkWeight P B.T A
  have sym : ∀ i j, u i j = u j i := bulkWeight_symm _ _ _
  have u₁ : e.left < e.right := e.property.1
  have u₂ : f.left < f.right := f.property.1
  have d : e.left = f.left → e.right ≠ f.right :=
    fun m h => p.1 (Subtype.ext (Prod.ext m h))
  change u e.left e.right * u f.left f.right ≤ R
  rcases p.2 with h|h|h|h
  · rw [sym e.left,h]
    exact two_edges w z l _ _ _ (by omega) (d h) (by omega)
  · rw [sym e.left,sym f.left,h]
    exact two_edges w z l _ _ _ (by omega) (by omega) (by omega)
  · rw [h]
    exact two_edges w z l _ _ _ (by omega) (by omega) (by omega)
  rw [sym f.left,h]
  exact two_edges w z l _ _ _ (by omega) (fun m => d m h) (by omega)

end
end CoulombR3.Section3.Stop
