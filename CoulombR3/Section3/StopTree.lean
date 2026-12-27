import CoulombR3.Section3.StopTerminal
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

lemma ac_of_card {H : G.Subgraph} (h : H.Connected)
    (c : H.edgeSet.ncard + 1 = H.verts.ncard) : H.coe.IsAcyclic := by
  apply (isTree_iff_connected_and_card.mpr ⟨h.coe,?_⟩).2
  rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,Nat.card_coe_set_eq]; exact c

def placed (G : SimpleGraph V) {φ : V → Fin n} (p : Injective φ) : Full n :=
  SimpleGraph.Subgraph.map (G':=⊤) (G:=G)
    (⟨φ,fun h => p.ne h.ne⟩ : G →g (⊤ : SimpleGraph (Fin n))) ⊤

variable {φ : V → Fin n} (p : Injective φ)

lemma placed_set : (placed G p).edgeSet = Sym2.map φ '' G.edgeSet := by
  unfold placed; rw [Subgraph.edgeSet_map,Subgraph.edgeSet_top]; rfl

lemma placed_size : (placed G p).edgeSet.ncard = G.edgeSet.ncard := by
  rw [placed_set,ncard_image_of_injective _ (Sym2.map.injective p)]

lemma placed_tree (u : G.IsTree) : (placed G p).Connected ∧ (placed G p).coe.IsAcyclic := by
  let a := placed G p
  have v : a.verts = range φ := by
    change φ '' (univ : Set V) = _; rw [image_univ]
  let g : G →g a.coe :=
    ⟨fun i => ⟨φ i,by rw [v]; exact mem_range_self _⟩,fun {i j} m =>
      ⟨i,j,m,rfl,rfl⟩⟩
  have h : Surjective g := by
    rintro ⟨x,hx⟩
    rw [v] at hx
    obtain ⟨i,rfl⟩ := hx
    exact ⟨i,rfl⟩
  have t : a.Connected := ⟨SimpleGraph.Connected.map g h u.connected⟩
  refine ⟨t,ac_of_card t ?_⟩
  have m := (isTree_iff_connected_and_card.mp u).2
  rw [Nat.card_coe_set_eq] at m
  rw [v,placed_size,ncard_range_of_injective p]
  exact m

end
end CoulombR3.Section3.Stop
