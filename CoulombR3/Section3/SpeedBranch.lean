import CoulombR3.Section3.SpeedFlow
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
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

lemma deeper_pos (tree : G.IsTree) (d : G.dist o u ≤ G.dist o y) (ne : u ≠ y) :
    0 < G.dist o y := by
  apply Nat.pos_of_ne_zero
  intro z
  exact ne ((tree.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (d.trans_eq z))).symm.trans
    (tree.connected.dist_eq_zero_iff.mp z))

lemma cannot (tree : G.IsTree) (d : G.dist o u ≤ G.dist o y) (ne : u ≠ y) :
    y ∉ (treePath G tree o u).support := by
  intro h
  have h₁ := G.dist_le ((treePath G tree o u).takeUntil y h)
  have h₂ := (treePath G tree o u).length_takeUntil_le_length h
  rw [treePath_length] at h₂
  exact ne (rough_root_depth_injective G tree o u (treePath G tree o u).end_mem_support h
    (le_antisymm d (h₁.trans h₂)))

lemma flat {f : RoughPin} (n : y ∉ (treePath G tree o u).support) :
    smooth B L tree o (update p y f) s z u = smooth B L tree o p s z u :=
  roughArrayForest_ancestor G tree o (still B V) L (Kick.zero B) ∅ (update p y f) p
    _ _ u (fun w h => update_of_ne (by rintro rfl; exact n h) _ _) (fun _ _ => rfl)

lemma child (h : 0 < G.dist o y) (m : (p y).1 ∈ Kick.span B) :
    atTime B L tree o p s z y (p y).1 =
      atTime B L tree o p s z (treeParent G tree o y h) (p y).1 + (p y).2 := by
  have a := roughArrayForest_child_at_raw G tree o (still B V) L (Kick.zero B) p
    (fun _ => start B L s z) h m m (p y).2.1 (p y).2.2 rfl
  dsimp only at a
  rw [(L.flow m _).initial m] at a
  exact a

lemma anchor (h : 0 < G.dist o y) (m : t ∈ Kick.span B) (x w : R3) :
    atTime B L tree o (update p y (t,x,w)) s z y t =
      atTime B L tree o p s z (treeParent G tree o y h) t + (x,w) := by
  have a := child (L:=L) (tree:=tree) (s:=s) (z:=z) (p:=update p y (t,x,w)) h
    (B:=B) (by simpa only [update_self])
  simp only [update_self,atTime,flat (rough_child_not_ancestor_of_parent G tree o y h)] at a
  exact a

lemma diameter (d : G.dist o u ≤ G.dist o y) (ne : u ≠ y)
    (ht : t ∈ Kick.span B) (x w w' : R3)
    (h : ‖smooth B L tree o (update p y (t,x,w)) s z y - smooth B L tree o p s z u‖ ≤ R)
    (h' : ‖smooth B L tree o (update p y (t,x,w')) s z y - smooth B L tree o p s z u‖ ≤ R) :
    ‖w-w'‖ ≤ gain B L * (2*R) := by
  have pos := deeper_pos tree d ne
  let a := atTime B L tree o p s z (treeParent G tree o y pos) t
  calc
    ‖w-w'‖ ≤ ‖(x,w)-(x,w')‖ := norm_snd_le ((x,w)-(x,w'))
    _ = ‖(a+(x,w))-(a+(x,w'))‖ := by rw [add_sub_add_left_eq_sub]
    _ ≤ _ := by
      unfold a
      rw [← anchor pos ht, ← anchor pos ht]
      refine (forward L (Kick.zero B) ht _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (gain_pos ..).le)
      rw [two_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (smooth B L tree o p s z u) _).trans
        (add_le_add h (by rw [norm_sub_rev]; exact h'))

end
end CoulombR3.Section3.VelocityTest
