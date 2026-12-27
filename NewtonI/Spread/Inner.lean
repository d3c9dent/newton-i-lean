import NewtonI.Spread.Preimage

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration
variable {H : Full n} {B : Coarse.Kit}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

def originMap (J : H.coe.Subgraph) := H.hom.comp J.hom
def onEdges (J : H.coe.Subgraph) := Sym2.map (originMap J)
lemma inject (J : H.coe.Subgraph) : Injective (originMap J) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
lemma injectE (J : H.coe.Subgraph) : Injective (onEdges J) :=
  Sym2.map.injective (inject _)

lemma inner_loop (cy : loopSet ⊤ S₀) (sub : (↑S₀ : Set _) ⊆ (J.map H.hom).edgeSet) :
    ∃ E, loopSet J.coe E ∧ E.image (onEdges J) = S₀ := by
  refine pullloop (inject J) cy ?_
  intro i j m
  have adj : (J.map H.hom).Adj i j := sub m
  obtain ⟨x,y,h,rfl,rfl⟩ := adj
  exact ⟨⟨x,J.edge_vert h⟩,⟨y,J.edge_vert h.symm⟩,h,rfl,rfl⟩

lemma onEdges_eq (j : Sym2 J.verts) :
    onEdges J j = embedEdge H (embedEdge J j) := by
  induction j using Sym2.ind with | _ x y => rfl

lemma inner_chords {E : Finset (Sym2 a.J.verts)} (cy : loopSet a.J.coe E) :
    (closing (twig a.q a.J) E).card ≤ r.g := by
  have h : ∀ e ∈ E, e ∈ a.J.coe.edgeSet := by
    obtain ⟨_,p,_,rfl⟩ := cy
    exact fun _ m => p.edges_subset_edgeSet (by simpa using m)
  have u : (closing (twig a.q a.J) E).image (embedEdge a.J) ⊆ chords a.q := by
    intro f m₁
    obtain ⟨e,m,rfl⟩ := Finset.mem_image.mp m₁
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨s,l⟩ := Finset.mem_filter.mp m
      have v : a.J.coe.Adj x y := h _ s
      exact mem_chords.mpr ⟨a.J.adj_sub v,fun k => l ⟨v,k⟩⟩
  have w := Finset.card_le_card u
  rw [Finset.card_image_of_injective _ (embed_inj _),card_chords] at w
  exact w.trans ((Nat.le_add_right ..).trans a.small.le)

end
end NewtonI.Spread
