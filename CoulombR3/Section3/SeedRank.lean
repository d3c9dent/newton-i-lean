import CoulombR3.Section3.SeedExact
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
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

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

lemma held_walk {x y : H.verts} (p : (q.tree ⊓ J.spanningCoe).Walk x y)
    (m : x ∈ J.verts) (v : y ∈ J.verts) : (part J q.tree).Reachable ⟨x,m⟩ ⟨y,v⟩ := by
  induction p with
  | nil => exact .refl _
  | @cons x z y e _ ih =>
    have g : J.Adj x z := e.2
    have u := J.edge_vert g.symm
    exact (show (part J q.tree).Adj ⟨x,m⟩ ⟨z,u⟩ from ⟨g,e.1⟩).reachable.trans (ih u v)

lemma internal_tree (tree : q.tree.IsTree) (held : Held tree J) (ξ : J.verts) :
    (part J q.tree).IsTree := by
  have : Nonempty J.verts := ⟨ξ⟩
  refine ⟨⟨?_⟩,part_acyclic tree.isAcyclic J⟩
  exact fun x y => held_walk (held.connect _ x.2 _ y.2).some x.2 y.2

lemma defect {G : SimpleGraph V} {H : G.Subgraph} (a : H.Connected) :
    graphNullity H.coe = H.edgeSet.ncard + 1 - H.verts.ncard := by
  rw [graphNullity,coe_edgeSet_ncard,card_connectedComponent_eq_one_iff.mpr a.coe,
    Nat.card_coe_set_eq]

lemma seed_rank {G : SimpleGraph V} {H : G.Subgraph} (a : H.Connected) (F : Finset (Sym2 V)) :
    seedRank29 F H = graphNullity H.coe + mark29 F H := by
  rw [seedRank29,defect a,Nat.card_coe_set_eq]

lemma mapped_defect (J : H.coe.Subgraph) (a : J.Connected) :
    graphNullity (J.map H.hom).coe = graphNullity J.coe := by
  have v : (J.map H.hom).verts.ncard = J.verts.ncard :=
    Set.ncard_image_of_injective _ H.hom_injective
  rw [defect a,defect (a.map _),v,←Reduction.card_edges,mapped_edges,
    Finset.card_image_of_injective _ (embed_inj H),Reduction.card_edges]

lemma count_inside (tree : q.tree.IsTree) (held : Held tree J)
    (c : J.Connected) :
    ((omitted q) ∩ Reduction.edges (J.map H.hom)).card = graphNullity J.coe := by
  obtain ⟨x,t⟩ := c.nonempty
  have e := (internal_tree tree held ⟨x,t⟩).card_edgeFinset
  rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at e
  have z : (omitted q) ∩ Reduction.edges (J.map H.hom) =
      Reduction.edges (J.map H.hom) \ (retained H q.tree ∩ Reduction.edges (J.map H.hom)) := by
    have h := mono_edges (mapped_le J)
    unfold omitted
    exact Finset.ext fun e => by simp only [Finset.mem_inter,Finset.mem_sdiff];grind
  rw [z,mapped_cut,Finset.card_image_of_injective _ (embed_inj H),
    Finset.card_sdiff_of_subset (by rw [retain_part];exact Finset.inter_subset_right),
    retained,Finset.card_image_of_injective _ (embed_inj J),Reduction.card_edges,defect c]
  omega

end
end CoulombR3.Section3.Specification
