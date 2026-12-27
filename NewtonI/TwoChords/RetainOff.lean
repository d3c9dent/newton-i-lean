-- Adapted from CoulombR3/Section3/RetainOff.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.RetainLap
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
open CoulombR3.Section3.TwoChords (many_marks separate)
variable {B : Coarse.Kit} [NewtonI.Spread.Short B] {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)
open SimpleGraph.Walk Reduction.Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {p : G.Walk x y} {q : G.Walk y x} {c : G.Walk x x} {n k : ℕ}
    {τ : Sym2 V → ℝ} {d a b : ℝ}

variable {M : Model V} {L₁ : Scene B V} {l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G} {R : ℝ}
    {P : V → PhasePoint} {Y : V → ℝ → PhasePoint} {J : Set ℝ}
    {Ω : Type} [MeasurableSpace Ω] {α β : ℝ≥0∞}
namespace Model

variable {R₁ : ℝ} {h : CoulombR3.Section3.Lag.Circuit V} {P₀ : l.rim → PhasePoint}
    {H₀ : l.rim → ℝ}

lemma off_sub (G : SimpleGraph V) (S : Finset V) :
    (outside G S).edgeFinset ⊆ G.edgeFinset := by
  intro e m
  obtain ⟨⟨x,y⟩,rfl⟩ := e.exists_rep
  exact SimpleGraph.mem_edgeFinset.mpr (show G.Adj x y from
    outside_le (show (outside G S).Adj x y from SimpleGraph.mem_edgeFinset.mp m))

lemma off_eq (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) :
    G.edgeFinset \ (outside G l.rimᶜ).edgeFinset = l.arcs := (no_chord l.clean).symm

lemma edge_split (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) :
    G.edgeFinset = Finset.univ.image l.label ∪ (outside G l.rimᶜ).edgeFinset := by
  have e : Finset.univ.image l.label = l.arcs := by
    ext i
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨by rintro ⟨j,rfl⟩;exact l.in_arcs _,l.from_label⟩
  rw [e,←off_eq l, Finset.sdiff_union_of_subset (off_sub ..)]

lemma stamped_ok (m : M.stamped E J Y τ ≠ 0) (t : e ∈ E) : τ e ∈ J :=
  Classical.byContradiction fun h => m (Finset.prod_eq_zero t (indicator_of_notMem h _))

def exterior (M : Model V) (B : Coarse.Kit) (L : RoughSpatialField)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (P : V → PhasePoint) :=
  let Y := fun i => path B L (P i)
  M.stamped (outside G l.rimᶜ).edgeFinset (M.window B (outside G l.rimᶜ) l.rimᶜ Y) Y

lemma lines_m (B : Coarse.Kit) (L : RoughSpatialField) (P : V → PhasePoint)
    (i : V) : Measurable (path B L (P i)) := (move_m B L).of_uncurry_right

lemma exterior_m (M : Model V) (B : Coarse.Kit) (L : RoughSpatialField)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (P : V → PhasePoint) : Measurable (M.exterior B L l P) := by
  have f : Family (fun _ : ℝ => fun i => path B L (P i)) :=
    fun i => (lines_m B L P i).comp measurable_snd
  exact M.stamped_m _ (f.window measurable_id) (lines_m B L P)

lemma by_ring (k : 4 ≤ M.C) (pd : 0 < d) (h : Wide l.arcs τ d)
    (b : P ∈ boxPhase R V)
    (m : M.stamped G.edgeFinset (M.strict B G (fun i => path B L (P i)))
        (fun i => path B L (P i)) τ ≠ 0) :
    ∃ n, octave d n ≤ 1 ∧
      M.stamped G.edgeFinset (M.strict B G (fun i => path B L (P i)))
        (fun i => path B L (P i)) τ ≤
        M.lap B L l R (octave d n) (CoulombR3.Section3.Spread.skim l.rim P) (τ ∘ l.label) *
          M.exterior B L l P τ := by
  let Y := fun i => path B L (P i)
  have ok (e) (j : e ∈ l.arcs) : τ e ∈ M.strict B G Y :=
    stamped_ok m (by rw [← off_eq l] at j;exact (Finset.mem_sdiff.mp j).1)
  obtain ⟨n,w,ht⟩ := ring_band l h pd (fun e j => (ok e j).1.1) k
  refine ⟨_,w,?_⟩
  have m₀ : CoulombR3.Section3.Spread.skim l.rim P ∈ boxPhase R l.rim := fun i => b i.val
  rw [lap,ite_eq_left ⟨m₀,ht⟩, ← arcs_prod M B L l P τ,stamped,
    ←Finset.prod_sdiff (off_sub G l.rimᶜ),off_eq l]
  refine mul_le_mul' (le_of_eq (Finset.prod_congr rfl fun e j =>
    indicator_of_mem (ok e j) _)) ?_
  exact Finset.prod_le_prod fun e _ => indicator_le_indicator_of_subset
    (M.strict_off B G Y l.rimᶜ) bot_le _

end Model

end
end NewtonI.TwoChords
