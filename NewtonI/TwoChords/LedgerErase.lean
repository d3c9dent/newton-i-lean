-- Adapted from CoulombR3/Section3/LedgerErase.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerBorel
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E : Finset (Sym2 V)}
    {s t a b c p q r d C R K Q : ℝ} {J : Set ℝ} {n k : ℕ}
    {X Y Z : ℝ → PhasePoint} {H : V → ℝ → PhasePoint}
    {P P' : V → PhasePoint} {z₀ : PhasePoint} {α β γ : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω]

variable {M : Model V} {L₁ : Scene B V}

namespace Model

lemma lines_ne (l : y ≠ x) : L₁.lines (update P x z₀) y = L₁.lines P y := by
  simp [Scene.lines,l]

lemma lines_free (r : M.ready L₁ G S) (hx : x ∈ S) :
    L₁.lines (update P x z₀) x = path B L₁.data.field z₀ := by
  simp [Scene.lines,r.1 x hx]

lemma widens (M : Model V) (L₁ : Scene B V) (P : V → PhasePoint) (x : V) (z₀ : PhasePoint) :
    M.window B G S (L₁.lines (update P x z₀)) ⊆
      M.window B (G.deleteIncidenceSet x) (S.erase x) (L₁.lines P) := by
  rintro t ⟨ht,a,b⟩
  refine ⟨ht,?_,?_⟩
  · intro i j e
    obtain ⟨q,n,p⟩ := deleteIncidenceSet_adj.mp e
    rw [← lines_ne (z₀:=z₀) n, ← lines_ne (z₀:=z₀) p]
    exact a i j q
  · have xn : ∀ i ∈ CoulombR3.Section3.TwoChords.CoreGraph.live (G.deleteIncidenceSet x) (S.erase x), i ≠ x := by
      intro i h
      obtain ⟨j,q⟩ := ((G.deleteIncidenceSet x).degree_pos_iff_exists_adj _).mp (mem_live.mp h).2
      exact (deleteIncidenceSet_adj.mp q).2.1
    intro i hi j hj ne
    rw [← lines_ne (z₀:=z₀) (xn _ hi), ← lines_ne (z₀:=z₀) (xn _ hj)]
    exact b _ (live_less hi) _ (live_less hj) ne

lemma mark_next (h : e ∈ (G.deleteIncidenceSet x).edgeFinset) :
    M.mark B G S (L₁.lines (update P x z₀)) e ≤
      M.mark B (G.deleteIncidenceSet x) (S.erase x) (L₁.lines P) e := by
  obtain ⟨⟨i,j⟩,rfl⟩ := e.exists_rep
  have m : (G.deleteIncidenceSet x).Adj i j := SimpleGraph.mem_edgeFinset.mp h
  obtain ⟨_,n,p⟩ := deleteIncidenceSet_adj.mp m
  apply (lintegral_mono_set (M.widens (G:=G) (S:=S) L₁ P x z₀)).trans
  apply le_of_eq
  change (∫⁻ t in _, M.test _ s(i,j) t) = (∫⁻ t in _, M.test _ s(i,j) t)
  simp only [test_pair, lines_ne n, lines_ne p]

lemma pieces (G : SimpleGraph V) (x : V) :
    G.edgeFinset \ G.incidenceFinset x = (G.deleteIncidenceSet x).edgeFinset := by
  ext e
  induction e using Sym2.inductionOn with
  | mk i j =>
    simp only [G.incidenceFinset_eq_filter, Finset.mem_sdiff, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset, mem_edgeSet, deleteIncidenceSet_adj, Sym2.mem_iff]
    grind

lemma split_cost (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V)
    (P : V → PhasePoint) (x : V) (z₀ : PhasePoint) :
    M.cost L₁ G S (update P x z₀) ≤
      (∏ e ∈ G.incidenceFinset x, M.mark B G S (L₁.lines (update P x z₀)) e) *
      M.cost L₁ (G.deleteIncidenceSet x) (S.erase x) P := by
  let F := M.mark B G S (L₁.lines (update P x z₀))
  have e := Finset.prod_sdiff (f:=F) (G.incidenceFinset_subset x)
  rw [pieces, mul_comm] at e
  change (∏ i ∈ G.edgeFinset, F i) ≤ _
  rw [← e]
  refine mul_le_mul' le_rfl ?_
  let H := M.mark B (G.deleteIncidenceSet x) (S.erase x) (L₁.lines P)
  have h : (∏ i ∈ (G.deleteIncidenceSet x).edgeFinset, F i) ≤
      ∏ i ∈ (G.deleteIncidenceSet x).edgeFinset, H i :=
    Finset.prod_le_prod (fun i hi => mark_next hi)
  unfold cost product
  convert h using 1
  congr!

lemma incidence₁ (a : G.Adj x y) (d : G.degree x = 1) :
    G.incidenceFinset x = {s(x,y)} :=
  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
    (mem_incidenceFinset.mpr ((G.mem_incidenceSet x y).mpr a))) (by
      rw [G.card_incidenceFinset_eq_degree, d, Finset.card_singleton])).symm

lemma incidence₂ (a : G.Adj x u) (c : G.Adj x v) (n : u ≠ v) (d : G.degree x = 2) :
    G.incidenceFinset x = {s(x,u),s(x,v)} := by
  symm
  refine Finset.eq_of_subset_of_card_le (Finset.insert_subset
    (mem_incidenceFinset.mpr ((G.mem_incidenceSet x u).mpr a)) (Finset.singleton_subset_iff.mpr
      (mem_incidenceFinset.mpr ((G.mem_incidenceSet x v).mpr c)))) ?_
  rw [G.card_incidenceFinset_eq_degree, d, Finset.card_pair (by simp [n,a.ne.symm])]

end Model

end
end NewtonI.TwoChords
