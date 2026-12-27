import CoulombR3.Section3.StopTreeFee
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

def links (i : Fin n) : Arm n → Finset (Sym2 (Fin n))
  | .inl j => {s(i,j)}
  | .inr (j,k) => {s(i,j),s(j,k)}

def joint : Arm n → Fin n
  | .inl j => j
  | .inr (j,_) => j

lemma joint_mem (a : Arm n) : joint a ∈ a.vertices := by
  rcases a with j|⟨j,k⟩ <;> simp [Arm.vertices,joint]
lemma joint_link (i : Fin n) (a : Arm n) : s(i,joint a) ∈ links i a := by
  rcases a with j|⟨j,k⟩ <;> simp [links,joint]

lemma fork_ne {k : Fin n} (w : Arm.ValidFrom i (.inr (j,k))) :
    i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  simpa [Arm.ValidFrom,Arm.vertices,Arm.Distinct,and_assoc] using w

lemma link_info (ha : Arm.ValidFrom i a) :
    (links i a).card = a.vertices.card ∧ a.vertices.card ≤ 2 ∧
    ∀ x y, s(x,y) ∈ links i a → x ≠ y ∧ (x = i ∨ x ∈ a.vertices) ∧
      (x = i → y = joint a) := by
  rcases a with j|⟨j,k⟩
  · have : i ≠ j := by simpa [Arm.ValidFrom,Arm.vertices] using ha.1
    simp [links,Arm.vertices,joint]
    grind
  obtain ⟨p,q,r⟩ := fork_ne ha
  have e : s(i,j) ≠ s(j,k) := by simp [p,q]
  simp [links,Arm.vertices,Finset.card_insert_of_notMem,e,r,joint]
  grind

lemma link_prod (w : Reads u v) (ha : Arm.ValidFrom i a) :
    ∏ e ∈ links i a, v e = Arm.weight u i a := by
  rcases a with j|⟨j,k⟩
  · have q : i ≠ j := by simpa [Arm.ValidFrom,Arm.vertices] using ha.1
    simp [links,Arm.weight,w _ _ q]
  obtain ⟨p,q,r⟩ := fork_ne ha
  have e : s(i,j) ≠ s(j,k) := by simp [p,q]
  simp [links,Finset.prod_insert,e,Arm.weight,w _ _ p,w _ _ r]

lemma link_overlap (ha : Arm.ValidFrom i a) (hb : Arm.ValidFrom i b)
    (d : Disjoint a.vertices b.vertices) : Disjoint (links i a) (links i b) := by
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro l m
    obtain ⟨p,q,q'⟩ := (link_info ha).2.2 _ _ l
    obtain ⟨_,r,r'⟩ := (link_info hb).2.2 _ _ m
    by_cases h : x = i
    · exact Finset.disjoint_left.mp d (joint_mem a) ((q' h).symm.trans (r' h) |>.symm ▸ joint_mem b)
    exact Finset.disjoint_left.mp d (q.resolve_left h) (r.resolve_left h)

end
end CoulombR3.Section3.Stop
