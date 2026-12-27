import CoulombR3.Section3.StopTree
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

def Reads (u : Fin n → Fin n → ℝ) (v : Sym2 (Fin n) → ℝ) :=
  ∀ i j, i ≠ j → u i j = v s(i,j)

lemma reads_total (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    Reads (bulkWeight P B.T A) (Section3.total B A (labels hn hc)) := by
  intro i j d
  let e := labels hn hc s(i,j)
  change bulkWeight P B.T A i j = bulkWeight P B.T A e.left e.right
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i,j) (by simpa using d)) with ⟨l,r⟩|⟨l,r⟩
  · change e.left = i at l
    change e.right = j at r
    rw [l,r]
  change e.left = j at l
  change e.right = i at r
  rw [l,r,bulkWeight_symm]

lemma placed_bill (hu : ∀ i j, u i j = u j i) (s : Reads u v)
    (D : SimpleGraph (Fin m)) {φ : Fin m → Fin n} (p : Injective φ) :
    weightTreeProduct u hu D φ =
      ∏ e ∈ (Set.toFinite (placed D p).edgeSet).toFinset, v e := by
  unfold weightTreeProduct
  apply Finset.prod_bij (fun e _ => Sym2.map φ e)
  · intro e h
    rw [Set.Finite.mem_toFinset,placed_set]
    exact ⟨e,SimpleGraph.mem_edgeFinset.mp h,rfl⟩
  · exact fun _ _ _ _ h => Sym2.map.injective p h
  · intro e h
    rw [Set.Finite.mem_toFinset,placed_set] at h
    obtain ⟨x,m,rfl⟩ := h
    exact ⟨x,SimpleGraph.mem_edgeFinset.mpr m,rfl⟩
  intro e h
  induction e using Sym2.inductionOn with
  | _ i j =>
    have m : D.Adj i j := SimpleGraph.mem_edgeFinset.mp h
    exact s _ _ (p.ne m.ne)

def Trees (v : Sym2 (Fin n) → ℝ) (k : ℕ) (R : ℝ) :=
  ∀ H : Full n, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ k →
    ∏ e ∈ (Set.toFinite H.edgeSet).toFinset, v e ≤ R

lemma tree_charge {R : ℝ} (z : Trees v k R) (hu : ∀ i j, u i j = u j i) (s : Reads u v)
    (D : SimpleGraph (Fin m)) {φ : Fin m → Fin n} (p : Injective φ)
    (l : m ≤ k+1) (w : D.IsTree) : weightTreeProduct u hu D φ ≤ R := by
  rw [placed_bill hu s D p]
  obtain ⟨c,a⟩ := placed_tree p w
  apply z _ c a
  rw [placed_size]
  have b := (isTree_iff_connected_and_card.mp w).2
  rw [Nat.card_coe_set_eq,Nat.card_fin] at b
  omega

end
end CoulombR3.Section3.Stop
