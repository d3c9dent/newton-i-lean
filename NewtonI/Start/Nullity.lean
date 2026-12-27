import NewtonI.Start.Decay
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartNullity.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


/-! For maximum degree two, each component contributes at least three to
    the sum of (3 - degree).  This suffices even without the path exclusion. -/

lemma basin_degree (D : SimpleGraph V) (q : D.ConnectedComponent)
    (v : {v : V // D.connectedComponentMk v = q}) :
    D.degree v + 1 ≤ Fintype.card {v : V // D.connectedComponentMk v = q} := by
  rw [←card_neighborFinset_eq_degree, ←Finset.card_insert_of_notMem
    (show v.val ∉ D.neighborFinset v by simp), Fintype.card_subtype]
  apply Finset.card_le_card
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases Finset.mem_insert.mp hx with rfl|h
  · exact v.property
  · exact (ConnectedComponent.sound ((D.mem_neighborFinset _ _).mp h).symm.reachable).trans v.property

lemma basin_bound (D : SimpleGraph V) (deg : ∀ v, D.degree v ≤ 2) (q : D.ConnectedComponent) :
    (∑ v : {v : V // D.connectedComponentMk v = q}, D.degree v) + 3 ≤
      ∑ _v : {v : V // D.connectedComponentMk v = q}, (3:ℕ) := by
  let s := Fintype.card {v : V // D.connectedComponentMk v = q}
  have b : 1 ≤ s := by
    obtain ⟨v,h⟩ := q.nonempty_supp
    exact Fintype.card_pos_iff.mpr ⟨⟨v,h⟩⟩
  have a : (∑ v : {v : V // D.connectedComponentMk v = q}, D.degree v) ≤
      s * min 2 (s-1) := by
    have c := Finset.sum_le_sum (s:=Finset.univ) (fun (v : {v : V // D.connectedComponentMk v = q}) _ =>
      le_min (deg v.val) (Nat.le_sub_one_of_lt (basin_degree D q v)))
    simpa [s] using c
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  change _ ≤ s * 3
  have e : s * min 2 (s-1) + 3 ≤ s * 3 := by
    by_cases h : 3 ≤ s
    · rw [min_eq_left (by omega : 2 ≤ s-1)]
      omega
    · interval_cases s <;> decide
  omega

theorem nullity_two (D : SimpleGraph V) (deg : ∀ v, D.degree v ≤ 2) :
    3 * graphNullity D ≤ D.edgeSet.ncard := by
  let : Fintype D.ConnectedComponent := Fintype.ofFinite _
  have ds : (∑ v, D.degree v) = 2 * D.edgeFinset.card := by
    have a := D.sum_degrees_eq_twice_card_edges
    refine Eq.trans ?_ a
    apply Finset.sum_congr rfl
    intro v _
    simp only [←card_neighborFinset_eq_degree]
    congr 1
    ext; simp
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun q _ => basin_bound D deg q)
  rw [Finset.sum_add_distrib,Fintype.sum_fiberwise D.connectedComponentMk (fun v => D.degree v),
    Fintype.sum_fiberwise D.connectedComponentMk (fun _ => (3:ℕ)),
    Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,
    smul_eq_mul,smul_eq_mul,ds] at b
  have e : D.edgeSet.ncard = D.edgeFinset.card := by rw [← D.card_edgeSet,Set.fintypeCard_eq_ncard]
  rw [graphNullity,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,e]
  omega

end
end NewtonI.Start
