import CoulombR3.Section3.SeedPool
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}


open Reduction Reduction.Blocks
attribute [local instance high] Coordinates.Replay.liveEq
variable {F : SimpleGraph V} {a b : ℕ → ℝ} {o : Option V} {i j : ℕ}
  {L : List (Sym2 V)} {S : Finset (Live G F)} {P : List (F.ConnectedComponent × Live G F)}

lemma schedule_bound (c : G.Connected) (sub : F ≤ G) (ac : F.IsAcyclic)
    (p : Pruned left right (o.map F.connectedComponentMk) Finset.univ S P)
    (s : Schedule G F (o.map F.connectedComponentMk) w a b i S L j) :
    L.length ≤ 2*graphNullity G := by
  obtain ⟨R,rfl,nd,rs,tree,paid⟩ := trace_forest ac s
  let U := Finset.univ \ R.toFinset
  have pr : Pruned left right (o.map F.connectedComponentMk) U (S \ R.toFinset) P := by
    simpa [U] using prune_append p rs (.stop _)
  have au := peel_lift pr tree
  rw [List.length_map]
  obtain ⟨x⟩ := c.nonempty
  let z := F.connectedComponentMk (o.getD x)
  have base (y) (h : o.map F.connectedComponentMk = some y) : y = z := by
    unfold z
    cases o <;> simp at h ⊢; exact h.symm
  have count : U.card + Fintype.card (liftGraph U).ConnectedComponent = Fintype.card F.ConnectedComponent := by
    simp only [Fintype.card_eq_nat_card]; exact live_count au
  have bound := cut_bound left right (quotient_link c) _ U (sparse_of_forest au)
    (color U) (onto_color U) (fun e => mono_color e) (by
      intro y away free e h
      by_cases m : e ∈ S
      · exact paid U (prune_order pr).1 au y away free e m h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun r => m (rs r)⟩) z base count
  have sz : U.card = Fintype.card (Live G F) - R.length := by
    unfold U
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,List.toFinset_card_of_nodup nd]
  have le : R.length ≤ Fintype.card (Live G F) := by
    rw [← List.toFinset_card_of_nodup nd]; exact Finset.card_le_univ _
  have qr := quotient_rank c sub
  rw [← Fintype.card_eq_nat_card,← Fintype.card_eq_nat_card] at qr
  omega

lemma scheduled_bound (c : G.Connected) (sub : F ≤ G) (ac : F.IsAcyclic)
    (s : Scheduled G F w o a b i L) : L.length ≤ 2*graphNullity G := by
  obtain ⟨_,_,_,p,t,_⟩ := s
  exact schedule_bound c sub ac p t

end
end CoulombR3.Section3.Specification
