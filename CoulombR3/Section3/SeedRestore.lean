import CoulombR3.Section3.SeedSplit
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

def insideCost (q : Branch H) (J : H.coe.Subgraph) :=
  (Finset.univ.filter fun e : Ed q => lost q e ∧ e.val ∈ J.edgeSet).card

lemma chord_image (q : Branch H) :
    omitted q = (chords q).image (embedEdge H) := by
  have a : Reduction.edges H = H.coe.edgeFinset.image (embedEdge H) := by
    ext e
    simp only [Reduction.edges,Set.Finite.mem_toFinset,Finset.mem_image,
      SimpleGraph.mem_edgeFinset,← H.image_coe_edgeSet_coe]
    rfl
  rw [omitted,a,retained,← Finset.image_sdiff _ _ (embed_inj H)]; rfl

lemma delta_chord (m : 0 < (extra q J).card) :
    ∃ e ∈ chords q, e ∉ J.edgeSet := by
  obtain ⟨j,h⟩ := Finset.card_pos.mp m
  obtain ⟨u,v⟩ := Finset.mem_sdiff.mp h
  rw [chord_image] at u
  obtain ⟨e,g,rfl⟩ := Finset.mem_image.mp u
  refine ⟨e,g,fun a => v ?_⟩
  rw [mapped_edges]
  exact Finset.mem_image.mpr ⟨e,(Set.Finite.mem_toFinset _).mpr a,rfl⟩

lemma omitted_if {e : Sym2 H.verts} (m : e ∈ H.coe.edgeSet)
    (h : e ∉ q.order.forest.edgeSet) : e ∈ q.order.π.omitted := by
  rw [Order.forest,Plan.tree,edgeSet_deleteEdges] at h
  exact by_contra fun v => h ⟨m,v⟩

lemma inside_none (tree : q.tree.IsTree) (held : Held tree J)
    (c : J.Connected) (sub : q.order.forest ≤ q.tree) (span : q.tree ≤ H.coe)
    (l : Lengths q J) (small : graphNullity J.coe ≤ 1) : insideCost q J = 0 := by
  have h := count_inside tree held c
  rw [chord_image,mapped_edges,← Finset.image_inter _ _ (embed_inj H),
    Finset.card_image_of_injective _ (embed_inj H)] at h
  have eq : chords q ∩ Reduction.edges J = q.order.π.core := by
    refine Finset.eq_of_subset_of_card_le ?_ ((l.inner small).trans_eq h.symm)
    intro e m
    obtain ⟨a,b⟩ := Finset.mem_inter.mp m
    have v := (mem_chords.mp a)
    rcases Finset.mem_union.mp (omitted_if v.1 (fun k => v.2 (edgeSet_mono sub k))) with u|u
    · exact False.elim <| l.off _ u ((Set.Finite.mem_toFinset _).mp b)
    exact u
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun e m => ?_)
  obtain ⟨_,v,d⟩ := Finset.mem_filter.mp m
  have b : e.val ∈ q.order.π.core := by
    rcases Finset.mem_union.mp (omitted_if (edgeSet_mono span e.property) v) with b|b
    · exact False.elim <| l.off _ b d
    exact b
  exact (mem_chords.mp (Finset.mem_inter.mp (eq.symm ▸ b)).1).2 e.property

lemma bridge_paid (tree : q.tree.IsTree) (held : Held tree J)
    (c : J.Connected) (span : q.tree ≤ H.coe)
    (l : Lengths q J) (a : delta q J F₀ = 0) : bridges q = insideCost q J := by
  have t := outer_count span tree held c
  have u := l.outer
  unfold delta at a
  have z : covered q.order.π.outside = ∅ := Finset.card_eq_zero.mp (by omega)
  unfold bridges insideCost
  congr 1
  refine Finset.filter_congr fun e _ => ⟨fun v => ⟨v,?_⟩,And.left⟩
  have w := omitted_if (edgeSet_mono span e.property) v
  exact l.core _ (by simpa only [Plan.omitted,z,Finset.empty_union] using w)

end
end CoulombR3.Section3.Specification
