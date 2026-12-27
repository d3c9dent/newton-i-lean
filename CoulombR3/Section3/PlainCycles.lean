import CoulombR3.Section3.PlainPresent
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

def chords (q : Branch H) := H.coe.edgeFinset \ q.tree.edgeFinset

lemma card_chords (q : Branch H) : (chords q).card = (omitted q).card := by
  have a : Reduction.edges H = H.coe.edgeFinset.image (embedEdge H) := by
    ext e
    simp only [Reduction.edges,Set.Finite.mem_toFinset,Finset.mem_image,
      SimpleGraph.mem_edgeFinset,← H.image_coe_edgeSet_coe]
    rfl
  rw [omitted,a,retained,← Finset.image_sdiff _ _ (embed_inj H),
    Finset.card_image_of_injective _ (embed_inj H)]
  rfl

lemma mem_chords {e : Sym2 H.verts} :
    e ∈ chords q ↔ e ∈ H.coe.edgeSet ∧ e ∉ q.tree.edgeSet := by
  simp [chords]

def Checked (B : ExtendedBackground) (A d : ℝ) (P : GroupSystem n)
    (q : Branch H) (v : TreeVolume.Times q) :=
  ∀ j, PointCheck B A d P v j

lemma check_original {t : Pins.Times n} {f : Pins.Request n}
    (s : Result r B A k i hn hc m₀ q)
    (ht : t ∈ Pins.eligible B U r.base A d bM (labels hn hc) H
      (by exact_mod_cast hn : 3 ≤ (n:ℝ)) Z r.g k b r.ν f) :
    Checked B A d P q (project q t) := by
  intro j _ _
  exact (Pins.accepted B U r.base A d _ (ht.1 _ (mem_label s.sub.2 j)).2).2.1

theorem Visible.one (h : Visible B A P H) (s : q.tree ≤ H.coe) (tree : q.tree.IsTree)
    (o : Orientation q) (check : Checked B A d P q v) (ne : 0 < (omitted q).card) :
    HasOne B A d P o v := by
  rw [← card_chords] at ne
  obtain ⟨e,m⟩ := Finset.card_pos.mp ne
  induction e using Sym2.inductionOn with
  | _ u z =>
    obtain ⟨a,b⟩ := mem_chords.mp m
    have c := h.chord s tree a b
    exact ⟨tree,u,z,a,b,(present_edge c).2,fun _ => cycle_live o v c (fun j _ => check j)⟩

theorem Visible.many {M₀ r₀ : ℕ} (h : Visible B A P H) (s : q.tree ≤ H.coe)
    (tree : q.tree.IsTree) (f : FanPathBound (presentGraph P B.T A) M₀)
    (check : Checked B A d P q v) (ne : packK (2*r₀) M₀ ≤ (omitted q).card) :
    HasMany B A d r₀ M₀ q P v := by
  refine ⟨f,tree,chords q,fun _ m => edges_iff.mpr (mem_chords.mp m).1,
    ne.trans_eq (card_chords q).symm,?_,fun _ _ _ _ j _ => check j⟩
  intro e m
  exact h.chord s tree (mem_chords.mp m).1 (mem_chords.mp m).2
end
end CoulombR3.Section3.FirstEquality
