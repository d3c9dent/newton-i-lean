import CoulombR3.Section3.StopDepth
import CoulombR3.Section3.StopRecover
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

lemma arms_inj (h : IsArmFamily i s) (g : IsArmFamily i t) (e : armTree h = armTree g) :
    s = t := by
  ext a
  constructor
  · intro m
    obtain ⟨b,v,l⟩ := recover_joint h g e m
    rw [recover h g e m v l]; exact v
  intro m
  obtain ⟨b,v,l⟩ := recover_joint g h e.symm m
  rw [recover g h e.symm m v l]; exact v

def rooted (i : Fin n) (s : Finset (Arm n)) : Full n := if h : IsArmFamily i s then armTree h else ⊥

lemma arms_bill (i : Fin n) (r : Reads u v) (p : ∀ e, 0 ≤ v e) (L : ℝ) :
    armSum u i ⌊L⌋₊ ≤ ∑ H ∈ armFamily29 ⊤ i L,
      ∏ e ∈ (Set.toFinite H.edgeSet).toFinset, v e := by
  let S := (Finset.univ : Finset (Finset (Arm n))).filter
    (fun s => s.card ≤ ⌊L⌋₊ ∧ IsArmFamily i s)
  let g (H : Full n) := ∏ e ∈ (Set.toFinite H.edgeSet).toFinset, v e
  have z (s) (m : s ∈ S) : s.card ≤ ⌊L⌋₊ ∧ IsArmFamily i s := (Finset.mem_filter.mp m).2
  have d (s) (m : s ∈ S) : rooted i s = armTree (z s m).2 := dite_eq_left (z s m).2
  have inj : Set.InjOn (rooted i) S := by
    intro a u b w e
    rw [d _ u,d _ w] at e
    exact arms_inj _ _ e
  have sub : S.image (rooted i) ⊆ armFamily29 ⊤ i L := by
    intro x m
    obtain ⟨s,u,rfl⟩ := Finset.mem_image.mp m
    rw [d _ u]
    exact arms_member (z s u).2 (z s u).1
  have b : armSum u i ⌊L⌋₊ = ∑ H ∈ S.image (rooted i), g H := by
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro a m
    rw [d _ m]
    exact arms_product (z a m).2 r
  rw [b]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Finset.prod_nonneg fun e _ => p e

end
end CoulombR3.Section3.Stop
