import NewtonI.Pins.Layer

/-! Recover the actual unsynchronized path edges on the retained forest.
The path cover is part of the batch payment, so the bound and the paths
can never come from different executions of the reduction. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest

namespace PinLedger
variable {V : Type} [Fintype V] {D M U : SimpleGraph V}
local instance (priority := high) ledgerEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)
variable {w : Sym2 V → ℝ} {a b γ β : ℕ → ℝ} {q : Sym2 V → ℝ → ℝ}
    {g k : ℕ} {N δ : ℝ} {z : M.ConnectedComponent → V}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}
    {P : List (M.ConnectedComponent × Live D M)} {H : Finset (Live D M)}

lemma forgetRoot {C} (h : RootRun D M none w a b z i S C P H) :
    Run left right none (fun e : Live D M => w e.val) a b i S C P H := by
  induction h with
  | done co rd => exact .done co rd
  | next co fo pr _ _ ih => exact .next co fo pr ih

lemma forgetTrace {pay} (h : BoundTrace D M none w a b z pay i S L j P H) :
    Journal D M none w a b i S L j P H := by
  induction h with
  | stop r => exact .stop (forgetRoot r)
  | batch run cl link core ready tk ac ch _ _ ih =>
    exact .batch (forgetRoot run) cl link core ready tk ac ch ih

/-- Only the forest portion of each fundamental cycle receives a window restriction. -/
def Covers (D M U : SimpleGraph V) (q : Sym2 V → ℝ → ℝ) (w : Sym2 V → ℝ)
    (N : ℝ) (γ : ℕ → ℝ) (k : ℕ) (F : Finset (Sym2 V))
    (n : ℕ) (B T : Finset (Live D M)) : Prop :=
  BatchSync D U q w N γ n B T ∧
    ∀ ch : Chords B T w, BoundedBatchSync D M U q w N γ k n B T ch ∧
      ∀ e he, ∀ f ∈ (chordWalk ch e he).edges, f ∈ F

lemma enlarge {F F' : Finset (Sym2 V)} (sub : F ⊆ F')
    (h : BoundTrace D M none w a b z (Covers D M U q w N γ k F) i S L j P H) :
    BoundTrace D M none w a b z (Covers D M U q w N γ k F') i S L j P H := by
  induction h with
  | stop r => exact .stop r
  | batch run cl link core ready tk ac ch pay _ ih =>
    exact .batch run cl link core ready tk ac ch ⟨pay.1,fun c =>
      ⟨(pay.2 c).1,fun e he f hf => sub ((pay.2 c).2 e he f hf)⟩⟩ ih

lemma record (sub : M ≤ D) (mt : Matching M)
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1 / 10)
    (rank : graphNullity D < g) (data : Profile D M w q g N δ a b γ β)
    (hk : ∀ n, n < 2*g → Sync.size g (β n) ≤ k)
    (hj : j < 2*g) (hU : liftGraph H ≤ U)
    (h : BoundTrace D M none w a b z (BatchSync D U q w N γ) i S L j P H) :
    ∃ F : Finset (Sym2 V), F.card ≤ L.length * k ∧ (↑F : Set _) ⊆ U.edgeSet ∧
      BoundTrace D M none w a b z (Covers D M U q w N γ k F) i S L j P H := by
  induction h with
  | stop r => exact ⟨∅, by simp, by simp, .stop r⟩
  | @batch i S C Q K B T L j W H run cl link core ready tk ac ch pay tail ih =>
    obtain ⟨F,fc,fu,ft⟩ := ih hj ((Blocks.lift_mono Finset.subset_union_right).trans hU)
    have start := boundTrace_start tail
    have nlt : i + C.length < 2 * g := by omega
    have tu : liftGraph T ≤ U := (Blocks.lift_mono Finset.subset_union_left).trans hU
    have bd := bounded_batch_of_profile sub mt hn hd hs rank data hk nlt link core ready ch tu
    let path : Live D M → Finset (Sym2 V) := fun e =>
      if he : e ∈ B \ T then (chordWalk ch e he).edges.toFinset else ∅
    let E := (B \ T).biUnion path
    have eq (e) (he : e ∈ B \ T) : path e = (chordWalk ch e he).edges.toFinset :=
      dite_eq_left he
    have ec : E.card ≤ (B \ T).card * k := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ e ∈ B \ T, (path e).card
          ≤ ∑ _e ∈ B \ T, k := by
            refine Finset.sum_le_sum fun e he => ?_
            rw [eq e he]
            exact (Finset.card_le_card (Finset.subset_insert _ _)).trans (bd e he).2.2.2.2
        _ = _ := by simp
    refine ⟨E ∪ F, (Finset.card_union_le _ _).trans ((Nat.add_le_add ec fc).trans ?_), ?_,
      .batch run cl link core ready tk ac ch ⟨pay, ?_⟩ (enlarge Finset.subset_union_right ft)⟩
    · rw [← Nat.add_mul]
      apply Nat.mul_le_mul_right
      simp only [List.length_append, List.length_map, Finset.length_toList]
      omega
    · intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · obtain ⟨e,he,hfe⟩ := Finset.mem_biUnion.mp hf
        rw [eq e he] at hfe
        exact edgeSet_mono tu ((chordWalk_spec ch e he).2 _ (List.mem_toFinset.mp hfe)).1
      · exact fu hf
    · intro c
      refine ⟨bd,fun e he f hf => Finset.mem_union_left _ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨e,he, by rw [eq e he]; exact List.mem_toFinset.mpr hf⟩

end PinLedger
end
end NewtonI.Physical
