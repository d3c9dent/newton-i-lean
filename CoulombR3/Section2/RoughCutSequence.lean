import CoulombR3.Section2.RoughCutUpstream

/-! Rebuild the detached forest along the actual ordered cuts. -/

open Set SimpleGraph MeasureTheory

namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]

structure RoughBandCutSpec (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V) where
  segment : RoughOutwardFour U hU root
  first : Fin 4
  second : Fin 4
  ordered : first.val < second.val
  degree : ∀ k, first.val < k → k ≤ second.val → U.degree (segment.walk.getVert k) = 2

namespace RoughBandCutSpec

variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}

noncomputable def replace {a b : ℝ} (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (c : RoughBandCutSpec U hU root) (state : RoughRootedForest V a b × (V → PhasePoint)) :
    RoughRootedForest V a b × (V → PhasePoint) :=
  let v := c.segment.child c.second
  (state.1.detach v, Function.update state.2 v (state.1.vertexPhase B h0 state.2 v))

/-- Successively declaring the second pin's child to be a root
reproduces the original phases at every vertex kept throughout the
cut sequence. -/
theorem fold_replace_keeps_phase {a b : ℝ} (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (cuts : List (RoughBandCutSpec U hU root))
    (state : RoughRootedForest V a b × (V → PhasePoint))
    (hparent : ∀ v p pin, state.1.parent v = some (p,pin) →
      U.Adj p v ∧ U.dist root p < U.dist root v)
    (v : V) (hkeep : ∀ c ∈ cuts, v ∉ c.segment.discarded c.first c.second) :
    let out := cuts.foldl (fun s c => c.replace B h0 s) state
    out.1.vertexPhase B h0 out.2 v = state.1.vertexPhase B h0 state.2 v := by
  induction cuts generalizing state with
  | nil => rfl
  | cons c cuts ih =>
    let next := c.replace B h0 state
    have hnext (v p pin) (hv : next.1.parent v = some (p,pin)) :
        U.Adj p v ∧ U.dist root p < U.dist root v := by
      change (state.1.detach (c.segment.child c.second)).parent v = some (p,pin) at hv
      by_cases he : v = c.segment.child c.second
      · simp [RoughRootedForest.detach, he] at hv
      · exact hparent v p pin (by simpa [RoughRootedForest.detach, he] using hv)
    have htail : ∀ d ∈ cuts, v ∉ d.segment.discarded d.first d.second :=
      fun d hd => hkeep d (List.mem_cons_of_mem _ hd)
    exact (ih next hnext htail).trans
      (rough_band_cut_retains c.segment c.first c.second c.degree state.1 hparent
        B h0 state.2 v (hkeep c List.mem_cons_self))

/-- The endpoint hit is exactly preserved in the new phase coordinates
after the entire cut sequence. -/
theorem fold_replace_keeps_hit {a b : ℝ} (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (cuts : List (RoughBandCutSpec U hU root))
    (state : RoughRootedForest V a b × (V → PhasePoint))
    (hparent : ∀ v p pin, state.1.parent v = some (p,pin) →
      U.Adj p v ∧ U.dist root p < U.dist root v)
    (v w : V) (hv : ∀ c ∈ cuts, v ∉ c.segment.discarded c.first c.second)
    (hw : ∀ c ∈ cuts, w ∉ c.segment.discarded c.first c.second)
    {g g' : ℝ → R3} (hg : IntegrableOn g (Icc a b)) (hg' : IntegrableOn g' (Icc a b))
    (I : Set ℝ) (η : ℝ) :
    let out := cuts.foldl (fun s c => c.replace B h0 s) state
    (∃ t ∈ I, ‖(out.1.vertexAt B h0 hg out.2 v t).1 -
      (out.1.vertexAt B h0 hg' out.2 w t).1‖ ≤ η) ↔
    (∃ t ∈ I, ‖(state.1.vertexAt B h0 hg state.2 v t).1 -
      (state.1.vertexAt B h0 hg' state.2 w t).1‖ ≤ η) := by
  dsimp only
  unfold RoughRootedForest.vertexAt
  rw [fold_replace_keeps_phase B h0 cuts state hparent v hv,
    fold_replace_keeps_phase B h0 cuts state hparent w hw]

end RoughBandCutSpec
end CoulombR3.Section2
