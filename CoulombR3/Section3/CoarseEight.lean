import CoulombR3.Section3.CoarseHeld
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} {cp : 1 ≤ C}

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}

variable (panel : Panel w B U M ε d Z D A C k b n data)
  {anchor : (Ed q → RoughPin) → ℝ} {a : Ed q → RoughPin} {z₂ : Phases (Ed q) × PhasePoint}
  {E₁ : Set (Config (Ed q))}

variable {J : H.coe.Subgraph} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

namespace Held
variable (h : Held tree J)
include h

theorem parent (r : x ∈ J.verts) (t : y ∈ J.verts) (g : 0 < q.tree.dist x y) :
    treeParent q.tree tree x y g ∈ J.verts := by
  have a := rough_parent_path_subset q.tree tree g
    (treePath q.tree tree x (treeParent q.tree tree x y g)).end_mem_support
  exact not_not.mp (h.closed r y (not_not.mpr t) _ a)

lemma count_le (p : q.tree.Walk a₁ b₁) :
    (p.edges.toFinset \ Reduction.edges J).card ≤ p.edges.countP (roughExteriorEdge (outside J)) := by
  rw [List.countP_eq_length_filter]
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro e m
  obtain ⟨t,n⟩ := Finset.mem_sdiff.mp m
  rw [List.mem_toFinset] at t ⊢
  refine List.mem_filter.mpr ⟨t,?_⟩
  unfold roughExteriorEdge
  refine @decide_eq_true (∃ u ∈ e, outside J u) (Classical.propDecidable _) ?_
  induction e using Sym2.ind with
  | _ a b =>
    by_cases ha : a ∈ J.verts
    · by_cases hb : b ∈ J.verts
      · exact (n ((Set.toFinite _).mem_toFinset.mpr (h.internal ha hb
          (show q.tree.Adj a b from p.edges_subset_edgeSet t)))).elim
      exact ⟨b,by simp,hb⟩
    exact ⟨a,by simp,ha⟩

lemma avoids (e : H.coe.Adj a₁ b₁) (n : ¬q.tree.Adj a₁ b₁) (u : s(a₁,b₁) ∉ J.edgeSet)
    (f : ¬ Long tree (outside J) a₁ b₁) :
    ∀ t ∈ (treePath q.tree tree a₁ b₁).edges, t ∉ J.edgeSet := by
  intro t m a
  have un : s(b₁,a₁) ∉ J.edgeSet := fun b => u (Sym2.eq_swap ▸ b)
  let p := treePath q.tree tree a₁ b₁
  have l := h.long b₁ a₁ e.symm (fun z => n z.symm) un p (treePath_isPath q.tree tree a₁ b₁) ⟨t,m,a⟩
  apply f
  apply le_trans l
  refine le_trans ?_ (h.count_le p)
  apply Finset.card_le_card
  intro e m
  simpa only [Finset.mem_sdiff,List.mem_toFinset] using m

lemma usable_out (r : x ∈ J.verts) (e : H.coe.Adj a₁ b₁) (n : ¬q.tree.Adj a₁ b₁)
    (u : s(a₁,b₁) ∉ J.edgeSet) : usable tree x (outside J) a₁ b₁ := by
  refine ⟨e.ne,n,or_iff_not_imp_left.mpr ?_⟩
  rintro f y ⟨m,g,t⟩ v
  have a := (treeParent_spec q.tree tree x y g).1
  exact h.avoids e n u f _ (path_edge tree a m t) (h.internal v (h.parent r v g) a)

lemma short_out (e : H.coe.Adj a₁ b₁) (n : ¬q.tree.Adj a₁ b₁)
    (u : s(a₁,b₁) ∉ J.edgeSet) (f : ¬ Long tree (outside J) a₁ b₁) :
    q.tree.dist a₁ b₁ < 8 := by
  let p := treePath q.tree tree a₁ b₁
  have b : ∀ t ∈ p.edges, roughExteriorEdge (outside J) t = true := by
    intro t m
    unfold roughExteriorEdge
    refine @decide_eq_true (∃ v ∈ t, outside J v) (Classical.propDecidable _) ?_
    induction t using Sym2.ind with
    | _ a b =>
      by_cases ha : a ∈ J.verts
      · exact ⟨b,by simp,fun hb => h.avoids e n u f _ m
          (h.internal ha hb (show q.tree.Adj a b from p.edges_subset_edgeSet m))⟩
      exact ⟨a,by simp,ha⟩
  exact lt_of_not_ge fun v => f (by
    rw [Long,List.countP_eq_length.mpr b,Walk.length_edges,treePath_length]
    exact v)
end Held

end
end CoulombR3.Section3.TreeVolume
