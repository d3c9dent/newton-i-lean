import CoulombR3.Section3.PlainTimeLaw
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

lemma retained_sub (s : q.tree ≤ H.coe) : retained H q.tree ⊆ Reduction.edges H := by
  intro j h
  obtain ⟨e,rfl⟩ := (mem_retained q).mp h
  exact (Set.Finite.mem_toFinset _).mpr (mem_label s e)

lemma size_tree (tree : q.tree.IsTree) :
    Fintype.card (Ed q) + 1 = H.verts.ncard ∧
    (retained H q.tree).card = Fintype.card (Ed q) := by
  have t := tree.card_edgeFinset
  have a : q.tree.edgeFinset.card = Fintype.card (Ed q) := by
    simp [Ed,SimpleGraph.edgeFinset]
  rw [a] at t
  rw [← Nat.card_eq_fintype_card (α:=H.verts),Nat.card_coe_set_eq] at t
  exact ⟨t,by rw [retained,Finset.card_image_of_injective _ (embed_inj H),a]⟩

lemma size_split (s : q.tree ≤ H.coe) (tree : q.tree.IsTree) :
    (omitted q).card + Fintype.card (Ed q) = H.edgeSet.ncard := by
  rw [← (size_tree tree).2,omitted,Finset.card_sdiff_add_card_eq_card (retained_sub s),
    Reduction.card_edges]

lemma rank_split (s : q.tree ≤ H.coe) (tree : q.tree.IsTree) (F : Finset (Sym2 (Fin n))) :
    Pins.rankH F H = (omitted q).card + (H.edgeSet ∩ (F : Set _)).ncard := by
  have := size_split s tree
  have := (size_tree tree).1
  unfold Pins.rankH
  omega

lemma tax_split (s : q.tree ≤ H.coe) (tree : q.tree.IsTree) (F : Finset (Sym2 (Fin n)))
    (c : ∀ e ∈ H.edgeSet, e ∈ F → e ∈ retained H q.tree) :
    Pins.rankH F H = (omitted q).card +
      (Finset.univ.filter (fun e : Ed q => label q e ∈ F)).card := by
  rw [rank_split s tree, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 1
  symm
  apply Finset.card_bij (fun e _ => label q e)
  · intro e h
    exact (Set.Finite.mem_toFinset _).mpr ⟨mem_label s e,(Finset.mem_filter.mp h).2⟩
  · exact fun _ _ _ _ t => label_injective q t
  · intro j h
    obtain ⟨m,f⟩ := (Set.Finite.mem_toFinset _).mp h
    obtain ⟨e,rfl⟩ := (mem_retained q).mp (c j m f)
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩,rfl⟩
end
end CoulombR3.Section3.FirstEquality
