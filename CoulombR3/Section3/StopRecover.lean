import CoulombR3.Section3.StopArmTree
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

lemma linked {x' : Fin n} (h : IsArmFamily i s) (m : a ∈ s) (v : x' ∈ a.vertices)
    (e : (armTree h).Adj x' j) : s(x',j) ∈ links i a := by
  obtain ⟨b,u,l⟩ := Finset.mem_biUnion.mp e
  have r := ((link_info (h.1 _ u)).2.2 _ _ l).2.1.resolve_left
    (show x' ≠ i from fun eq => (h.1 _ m).1 (eq ▸ v))
  have : a = b := by
    by_contra no
    exact Finset.disjoint_left.mp (h.2 a m b u no) v r
  exact this.symm ▸ l

lemma recover_joint (h : IsArmFamily i s) (u : IsArmFamily i t)
    (e : armTree h = armTree u) (m : a ∈ s) : ∃ b ∈ t, joint a = joint b := by
  have q : (armTree h).Adj i (joint a) := Finset.mem_biUnion.mpr ⟨a,m,joint_link ..⟩
  rw [e] at q
  obtain ⟨b,w,l⟩ := Finset.mem_biUnion.mp q
  exact ⟨b,w,((link_info (u.1 _ w)).2.2 _ _ l).2.2 rfl⟩

lemma recover (h : IsArmFamily i s) (u : IsArmFamily i t)
    (e : armTree h = armTree u) (ma : a ∈ s) (mb : b ∈ t) (l : joint a = joint b) :
    a = b := by
  have p : links i a = links i b := by
    have z {s t : Finset (Arm n)} {a b : Arm n} (h : IsArmFamily i s) (u : IsArmFamily i t)
        (e : armTree h = armTree u) (ma : a ∈ s) (mb : b ∈ t) (l : joint a = joint b) :
        links i a ⊆ links i b := by
      rcases a with j|⟨j,k⟩ <;> change j = joint b at l
      · exact Finset.singleton_subset_iff.mpr (l.symm ▸ joint_link i b)
      intro x m
      rcases Finset.mem_insert.mp m with rfl|r
      · exact l.symm ▸ joint_link i b
      rw [Finset.mem_singleton.mp r]
      have p : (armTree h).Adj j k := Finset.mem_biUnion.mpr ⟨_,ma,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      rw [e] at p
      exact linked u mb (show j ∈ b.vertices from l.symm ▸ joint_mem b) p
    exact Finset.Subset.antisymm (z h u e ma mb l) (z u h e.symm mb ma l.symm)
  have ha := h.1 _ ma
  have hb := u.1 _ mb
  rcases a with j|⟨j,k⟩ <;> rcases b with v|⟨v,w⟩ <;> simp only [joint] at l <;> subst v
  · rfl
  · have m : s(j,w) ∈ links i (.inl j) := by rw [p]; simp [links]
    have q := fork_ne hb
    simp [links] at m
    grind
  · have m : s(j,k) ∈ links i (.inl j) := by rw [←p]; simp [links]
    have q := fork_ne ha
    simp [links] at m
    grind
  have m : s(j,k) ∈ links i (.inr (j,w)) := by rw [←p]; simp [links]
  have q := fork_ne ha
  simp [links] at m
  grind

end
end CoulombR3.Section3.Stop
