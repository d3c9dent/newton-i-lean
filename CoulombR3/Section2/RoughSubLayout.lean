import CoulombR3.Section2.RoughActualBranches

/-! Restricting the packed schedule leaves each chosen physical cut
and its test on the original array unchanged. -/

open Set SimpleGraph MeasureTheory

namespace CoulombR3.Section2
open CoulombR3.Section1

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}

namespace RoughCutLayout

variable {Rest Rest' : Type*} {n m : ℕ} (L : RoughCutLayout n Rest U hU root)

/-- Retain any ordered subfamily without choosing the ordinary pair
again. The other pins revert to their original unselected coordinates. -/
theorem restrictSlots (e : Fin (m+1) ↪o Fin (n+1)) :
    ∃ (Rest' : Type u) (_ : Fintype Rest') (L' : RoughCutLayout m Rest' U hU root),
      ∀ i, L'.cut i = L.cut (e i) := by
  classical
  let inc : Fin (m+1) ⊕ Fin (m+1) ↪ Fin (n+1) ⊕ Fin (n+1) :=
    Function.Embedding.sumMap e.toEmbedding e.toEmbedding
  let f (j : Fin (m+1) ⊕ Fin (m+1)) := L.index (.inl (inc j))
  have hf : Function.Injective f :=
    fun _ _ h => inc.injective (Sum.inl.inj (L.index.injective h))
  let R := ↥((Set.range f)ᶜ : Set V)
  let I := (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl R)).trans
    (Equiv.sumCompl (· ∈ Set.range f))
  refine ⟨R,inferInstance,⟨(fun i => L.cut (e i)),I,?_,?_,?_,?_,?_⟩,fun _ => rfl⟩
  · exact fun i => L.first_eq (e i)
  · exact fun i => L.second_eq (e i)
  · exact fun i => L.gap (e i)
  · exact fun i j h => L.disjoint (e i) (e j) (fun hh => h (e.injective hh))
  · exact fun i j h => L.ordered (e i) (e j) (e.strictMono h)

variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)
variable (L' : RoughCutLayout m Rest' U hU root)

theorem raw_eq_of_cut_eq (i : Fin (n+1)) (j : Fin (m+1)) (h : L'.cut j = L.cut i)
    (p : V → RoughPin) :
    (roughReadRawPairs L'.index p).1 j = (roughReadRawPairs L.index p).1 i := by
  change (p (L'.index (.inl (.inl j))),p (L'.index (.inl (.inr j)))) =
    (p (L.index (.inl (.inl i))),p (L.index (.inl (.inr i))))
  rw [L'.first_eq,L'.second_eq,L.first_eq,L.second_eq,h]

theorem original_vertexPhase (p : V → RoughPin) (v : V) :
    L.vertexPhase B g h0 z ∅ (roughReadPinPairs L.index p) v =
      (roughArrayForest U hU root g h0 ∅ p).vertexPhase B h0 (fun _ => z) v := by
  unfold vertexPhase
  rw [roughDecodePins_initial]
  have hd : L.newRoots (∅ : Finset (Fin (n+1))) = ∅ := Finset.image_empty _
  rw [hd]
  congr 1
  funext w
  unfold placed
  split <;> simp

private theorem originalBridge_eq (i : Fin (n+1)) (j : Fin (m+1)) (h : L'.cut j = L.cut i)
    (p : V → RoughPin) :
    L'.originalBridgePin (roughReadPinPairs L'.index p) j =
      L.originalBridgePin (roughReadPinPairs L.index p) i := by
  have hvert := congrArg (fun c : RoughBandCutSpec U hU root =>
    c.segment.walk.getVert ((L.cut i).first.val + 2)) h
  simp only [originalBridgePin,roughDecodePins_initial,h,hvert]

theorem originalCut_eq (i : Fin (n+1)) (j : Fin (m+1)) (h : L'.cut j = L.cut i)
    (p : V → RoughPin) :
    L'.originalCut B g h0 z (roughReadPinPairs L'.index p) j =
      L.originalCut B g h0 z (roughReadPinPairs L.index p) i := by
  have hcell : (roughReadPinPairs L'.index p).1 j = (roughReadPinPairs L.index p).1 i :=
    congrArg roughCutCoordinates (L.raw_eq_of_cut_eq L' i j h p)
  have hsrc : L'.source j = L.source i :=
    congrArg (fun c : RoughBandCutSpec U hU root => c.segment.walk.getVert c.first.val) h
  have hb : L'.bridgeVertex j = L.bridgeVertex i := by
    have hvert := congrArg (fun c : RoughBandCutSpec U hU root =>
      c.segment.walk.getVert ((L.cut i).first.val + 2)) h
    simp only [bridgeVertex,L'.first_eq,L.first_eq,h,hvert]
  unfold originalCut
  rw [hcell,L.originalBridge_eq L' i j h p,
    L'.original_vertexPhase B g h0 z,L.original_vertexPhase B g h0 z]
  simp only [hsrc]
  -- Compare the fixed forces at the same three physical vertices.
  unfold cutFrom
  simp only [L'.first_eq,L'.second_eq,L.first_eq,L.second_eq,h,hb]

/-- The bad event is independent of what other cuts have been selected. -/
theorem badTest_eq_of_cut_eq [Fintype Rest] [Fintype Rest']
    (i : Fin (n+1)) (j : Fin (m+1)) (h : L'.cut j = L.cut i) (δ : ℝ) :
    (roughReadRawPairs L'.index ⁻¹' L'.badTest B g h0 z δ j) =
      roughReadRawPairs L.index ⁻¹' L.badTest B g h0 z δ i := by
  ext p
  simp only [Set.mem_preimage,L'.mem_badTest_iff B g h0 z,L.mem_badTest_iff B g h0 z,
    L'.raw_cells,L.raw_cells,L.raw_eq_of_cut_eq L' i j h p,L.originalCut_eq B g h0 z L' i j h p]

end RoughCutLayout
end CoulombR3.Section2
