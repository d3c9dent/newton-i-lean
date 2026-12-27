import CoulombR3.Section3.StopLinks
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

variable (h : IsArmFamily i s)

include h in
lemma sep_vertices : (s : Set (Arm n)).PairwiseDisjoint Arm.vertices :=
  fun _ a _ b c => h.2 _ a _ b c

include h in
lemma sep_links : (s : Set (Arm n)).PairwiseDisjoint (links i) :=
  fun _ a _ b c => link_overlap (h.1 _ a) (h.1 _ b) (h.2 _ a _ b c)

def armTree (h : IsArmFamily i s) : Full n where
  verts := ↑(insert i (s.biUnion Arm.vertices))
  Adj x y := s(x,y) ∈ s.biUnion (links i)
  adj_sub := by
    intro x y a
    obtain ⟨j,m,t⟩ := Finset.mem_biUnion.mp a
    exact ((link_info (h.1 _ m)).2.2 _ _ t).1
  edge_vert := by
    intro x y a
    obtain ⟨j,m,t⟩ := Finset.mem_biUnion.mp a
    rcases ((link_info (h.1 _ m)).2.2 _ _ t).2.1 with v|v
    · exact Finset.mem_insert.mpr (.inl v)
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j,m,v⟩)
  symm := ⟨fun x y a => by rwa [Sym2.eq_swap]⟩

include h
lemma arms_edges : (armTree h).edgeSet = ↑(s.biUnion (links i)) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => rfl

lemma arms_card :
    (armTree h).edgeSet.ncard + 1 = (armTree h).verts.ncard ∧
    (armTree h).edgeSet.ncard ≤ 2*s.card := by
  have a : i ∉ s.biUnion Arm.vertices := fun u => by
    obtain ⟨a,m,t⟩ := Finset.mem_biUnion.mp u
    exact (h.1 _ m).1 t
  rw [arms_edges,Set.ncard_coe_finset,Finset.card_biUnion (sep_links h)]
  constructor
  · change _ = (↑(insert i (s.biUnion Arm.vertices)) : Set (Fin n)).ncard
    rw [Set.ncard_coe_finset,Finset.card_insert_of_notMem a,Finset.card_biUnion (sep_vertices h)]
    exact congrArg (·+1) (Finset.sum_congr rfl fun j m => (link_info (h.1 _ m)).1)
  calc
    _ ≤ ∑ _j ∈ s, 2 := Finset.sum_le_sum fun j m => by
      obtain ⟨q,v,_⟩ := link_info (h.1 _ m)
      exact q.trans_le v
    _ = _ := by simp [mul_comm]

lemma arms_product (w : Reads u v) :
    ∏ a ∈ s, Arm.weight u i a =
      ∏ e ∈ (Set.toFinite (armTree h).edgeSet).toFinset, v e := by
  have m : (Set.toFinite (armTree h).edgeSet).toFinset = s.biUnion (links i) := by
    ext e
    rw [Set.Finite.mem_toFinset,arms_edges,Finset.mem_coe]
  rw [m,Finset.prod_biUnion (sep_links h)]
  exact Finset.prod_congr rfl fun j a => (link_prod w (h.1 _ a)).symm

end
end CoulombR3.Section3.Stop
