import CoulombR3.Section3.SeedRank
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

def extra (q : Branch H) (J : H.coe.Subgraph) :=
  omitted q \ Reduction.edges (J.map H.hom)
def externalMarks (J : H.coe.Subgraph) (F₀ : Set (Sym2 (Fin n))) :=
  (F₀ \ (J.map H.hom).edgeSet).ncard
def delta (q : Branch H) (J : H.coe.Subgraph) (F₀ : Set (Sym2 (Fin n))) :=
  (extra q J).card + externalMarks J F₀

lemma outer_count (sub : q.tree ≤ H.coe) (tree : q.tree.IsTree) (held : Held tree J)
    (c : J.Connected) :
    (extra q J).card + graphNullity J.coe = graphNullity H.coe := by
  have v : graphNullity H.coe = (omitted q).card := by
    have eq := (size_tree tree).1
    have sz := size_split sub tree
    rw [graphNullity,coe_edgeSet_ncard,card_connectedComponent_eq_one_iff.mpr
      (tree.connected.mono sub),Nat.card_coe_set_eq]; omega
  rw [v,←count_inside tree held c,extra,Finset.card_sdiff_add_card_inter]

lemma excess_eq (tree : q.tree.IsTree) (held : Held tree J) (c : J.Connected)
    (sub : q.tree ≤ H.coe) {F : Finset (Sym2 (Fin n))}
    (f : F₀ ⊆ H.edgeSet) (e : ∀ j ∈ H.edgeSet, j ∈ F ↔ j ∈ F₀) :
    Pins.rankH F H = seedRank29 F (J.map H.hom) + delta q J F₀ := by
  have t := count_inside tree held c
  have v : (extra q J).card + graphNullity J.coe = (omitted q).card := by
    rw [←t,extra,Finset.card_sdiff_add_card_inter]
  let L := (J.map H.hom).edgeSet
  have w : H.edgeSet ∩ (F : Set _) = F₀ :=
    Set.ext fun i => ⟨fun m => (e i m.1).mp m.2,fun g => ⟨f g,(e i (f g)).mpr g⟩⟩
  have b : L ∩ (F : Set _) = F₀ ∩ L := by
    rw [←w,inter_assoc,inter_comm (F : Set _) L,← inter_assoc,inter_eq_self_of_subset_right
      (Subgraph.edgeSet_mono (mapped_le J))]
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard F₀ L
  rw [rank_split sub tree,w,seed_rank (c.map _),mapped_defect J c,mark29,b,delta,externalMarks]
  unfold L at *
  omega

end
end CoulombR3.Section3.Specification
