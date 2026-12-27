import NewtonI.Start.Only
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartCode.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


open Reduction
variable {b σ ζ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}

abbrev Listing (s : Set V) (k : ℕ) := Fin k → Option (Sym2 s)
abbrev Record (V : Type) (k : ℕ) := Σ s : Set V, Trees s × Listing s k

def listed {s : Set V} (l : Listing s k) : Set (Sym2 V) :=
  {e | ∃ i u, l i = some u ∧ Sym2.map Subtype.val u = e}
def recover (p : Record V k) :=
  (Sym2.map Subtype.val '' p.2.1.1.edgeSet) ∪ listed p.2.2

lemma list_exists (s : Set V) (S : Finset (Sym2 V)) (card : S.card ≤ k)
    (sub : ∀ e ∈ S, ∃ u : Sym2 s, Sym2.map Subtype.val u = e) :
    ∃ l : Listing s k, listed l = ↑S := by
  have a : Fintype.card (↥S) ≤ Fintype.card (Fin k) := by simpa
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le a
  choose f hf using fun e : S => sub e.val e.property
  let l : Listing s k := fun i => if h : ∃ e, ι e = i then some (f h.choose) else none
  refine ⟨l,?_⟩
  ext e
  constructor
  · rintro ⟨i,u,eq,rfl⟩
    unfold l at eq
    split at eq
    next h =>
      cases Option.some.inj eq
      rw [hf]
      exact h.choose.property
    next => contradiction
  intro he
  let p : ↥S := ⟨e,he⟩
  refine ⟨ι p, f p,?_,hf p⟩
  simp [l]

def treeOf (w : Sym2 V → ℝ) (H : Item G m) :
    Trees (kruskalForest w H.1.sub).verts :=
  ⟨(kruskalForest w H.1.sub).coe,(spanning w (show H.1.sub.Connected from H.2)).2.1⟩

lemma record_exists (w : Sym2 V → ℝ) (H : Item G m) (J : Finset (Sym2 V))
    (r : stampedRank J H.1 ≤ k) :
    ∃ l : Listing (kruskalForest w H.1.sub).verts k,
      recover (V:=V) ⟨_,treeOf w H,l⟩ = H.1.sub.edgeSet := by
  let T := kruskalForest w H.1.sub
  have v : T.verts = H.1.sub.verts := kruskalFold_verts ..
  have sub (e : Sym2 V) (h : e ∈ chords w H.1.sub) :
      ∃ u : Sym2 T.verts, Sym2.map Subtype.val u = e := by
    have a : e ∈ H.1.sub.edgeSet := (Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp h).1
    rw [←H.1.sub.image_coe_edgeSet_coe] at a
    rw [v]
    obtain ⟨u,_,hu⟩ := a
    exact ⟨u,hu⟩
  obtain ⟨l,hl⟩ := list_exists T.verts _ ((chord_count w H J).1.trans r) sub
  refine ⟨l,?_⟩
  change (Sym2.map Subtype.val '' T.coe.edgeSet) ∪ listed l = H.1.sub.edgeSet
  rw [T.image_coe_edgeSet_coe,hl]
  have s := Subgraph.edgeSet_mono (kruskalForest_le w H.1.sub)
  ext e
  simp [chords,edges,T]
  exact @s e

end
end NewtonI.Start
