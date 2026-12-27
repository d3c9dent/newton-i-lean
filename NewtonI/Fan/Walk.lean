import NewtonI.Bulk.Event
import NewtonI.PathIntegrals
import CoulombR3.Section2.FanCatalogExpectation

/-! Newton-I §3.5. Adapted from the Fan proofs in CoulombR3.Section2.
The new tests use Newtonian characteristics, with the shared FanWalk and FanCandidate. -/
open Set MeasureTheory ProbabilityTheory NewtonI
open scoped BigOperators Classical ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
set_option maxHeartbeats 3600000
set_option maxRecDepth 4200

private lemma pull_continuous_fanHitScore (b : ℝ) :
    Continuous (fun z : PhasePoint × PhasePoint => fanHitScore b z.1 z.2) := by
  unfold fanHitScore
  fun_prop

namespace FanWalk
private lemma pull_mem_sampleLabels {N : ℕ} {W : FanWalk N} {i : Fin (W.nEdge + 1)}
    (hi : W.IsInternal i) : W.vert i ∈ W.sampleLabels := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

/-- The replacement phase at a path vertex. Endpoints are prescribed functions.
Internal vertices use only the sample restricted to this path. -/
noncomputable def pull_substitute {N : ℕ} (W : FanWalk N) (B : NewtonBackground)
    (left right : ℝ → PhasePoint) (x : W.sampleLabels → PhasePoint)
    (i : Fin (W.nEdge + 1)) (t : ℝ) : PhasePoint :=
  if hi : W.IsInternal i then B.Φ t (x ⟨W.vert i, pull_mem_sampleLabels hi⟩)
  else if i.val = 0 then left t else right t

private lemma pull_measurable_substitute {N : ℕ} (W : FanWalk N) (B : NewtonBackground)
    (left right : ℝ → PhasePoint) (i : Fin (W.nEdge + 1)) (t : ℝ) :
    Measurable (fun x => W.pull_substitute B left right x i t) := by
  classical
  by_cases hi : W.IsInternal i
  · simpa [pull_substitute, hi, Function.comp_def] using (B.hΦ_meas t).comp (measurable_pi_apply (⟨W.vert i, pull_mem_sampleLabels hi⟩ : W.sampleLabels))
  · simp only [pull_substitute, dite_eq_right hi]
    exact measurable_const

private lemma pull_continuousOn_substitute {N : ℕ} (W : FanWalk N) (B : NewtonBackground)
    {s : ℝ} (hs : s ≤ B.T) {left right : ℝ → PhasePoint}
    (hl : ContinuousOn left (Icc 0 s)) (hr : ContinuousOn right (Icc 0 s))
    (x : W.sampleLabels → PhasePoint) (i : Fin (W.nEdge + 1)) :
    ContinuousOn (W.pull_substitute B left right x i) (Icc 0 s) := by
  change ContinuousOn (fun t => W.pull_substitute B left right x i t) (Icc 0 s)
  by_cases hi : W.IsInternal i
  · have h := (B.hΦ_cont_pos (x ⟨W.vert i, pull_mem_sampleLabels hi⟩)).prodMk
      (B.hΦ_cont_vel (x ⟨W.vert i, pull_mem_sampleLabels hi⟩))
    simpa [pull_substitute, hi] using h.mono (Icc_subset_Icc le_rfl hs)
  · by_cases h0 : i.val = 0
    · simpa [pull_substitute, hi, h0] using hl
    · simpa [pull_substitute, hi, h0] using hr

/-- The cylinder used to test one path for a deterministic endpoint pair. -/
def pull_hitTest {N : ℕ} (W : FanWalk N) (B : NewtonBackground)
    (s b : ℝ) (left right : ℝ → PhasePoint) : Set (W.sampleLabels → PhasePoint) :=
  {x | ∀ j : Fin W.nEdge, ∃ t ∈ Icc 0 s,
    fanHitScore b (W.pull_substitute B left right x j.castSucc t)
      (W.pull_substitute B left right x j.succ t) < 5 * b}

set_option maxHeartbeats 1000000 in
theorem pull_measurableSet_hitTest {N : ℕ} (W : FanWalk N) (B : NewtonBackground)
    {s b : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ B.T)
    {left right : ℝ → PhasePoint} (hl : ContinuousOn left (Icc 0 s)) (hr : ContinuousOn right (Icc 0 s)) :
    MeasurableSet (W.pull_hitTest B s b left right) := by
  rw [show W.pull_hitTest B s b left right = ⋂ j : Fin W.nEdge,
    {x | ∃ t ∈ Icc 0 s, fanHitScore b (W.pull_substitute B left right x j.castSucc t)
      (W.pull_substitute B left right x j.succ t) < 5 * b} by ext; simp [pull_hitTest]]
  apply MeasurableSet.iInter
  intro j
  refine measurableSet_exists_strict_prefix_hit (score := fun (x : W.sampleLabels → PhasePoint) t =>
    fanHitScore b (W.pull_substitute B left right x j.castSucc t) (W.pull_substitute B left right x j.succ t)) hs₀ ?_ ?_
  · intro t
    let phases := fun x : W.sampleLabels → PhasePoint =>
      (W.pull_substitute B left right x j.castSucc t, W.pull_substitute B left right x j.succ t)
    have hm : Measurable phases :=
      (pull_measurable_substitute W B left right j.castSucc t).prodMk
        (pull_measurable_substitute W B left right j.succ t)
    change Measurable ((fun z : PhasePoint × PhasePoint => fanHitScore b z.1 z.2) ∘ phases)
    exact (pull_continuous_fanHitScore b).measurable.comp hm
  · intro x
    let phases := fun t : ℝ =>
      (W.pull_substitute B left right x j.castSucc t, W.pull_substitute B left right x j.succ t)
    have hp : ContinuousOn phases (Icc 0 s) :=
      (pull_continuousOn_substitute W B hs hl hr x j.castSucc).prodMk
        (pull_continuousOn_substitute W B hs hl hr x j.succ)
    change ContinuousOn ((fun z : PhasePoint × PhasePoint => fanHitScore b z.1 z.2) ∘ phases) (Icc 0 s)
    exact (pull_continuous_fanHitScore b).comp_continuousOn hp

private theorem pull_internal_vert_eq_of_code_eq {N : ℕ} {W W' : FanWalk N}
    (h : W.code = W'.code) {i : Fin (W.nEdge + 1)} {j : Fin (W'.nEdge + 1)}
    (hij : i.val = j.val) (hi : W.IsInternal i) :
    W.vert i = W'.vert j := by
  have hn := nEdge_eq_of_code_eq h
  have h299 := W.hn.2
  let k : Fin 299 := ⟨i.val - 1, by have := hi.2; omega⟩
  have hk : k.val + 1 = i.val := by dsimp [k]; have := hi.1; omega
  have he := congrArg (fun c => c.2 k) h
  have hW : k.val + 1 < W.nEdge := by rw [hk]; exact hi.2
  have hW' : k.val + 1 < W'.nEdge := by rwa [← hn]
  have hi' : (⟨k.val + 1, by omega⟩ : Fin (W.nEdge + 1)) = i := Fin.ext hk
  have hj' : (⟨k.val + 1, by omega⟩ : Fin (W'.nEdge + 1)) = j := Fin.ext (hk.trans hij)
  calc
    W.vert i = W.vert ⟨k.val + 1, by omega⟩ := congrArg W.vert hi'.symm
    _ = W'.vert ⟨k.val + 1, by omega⟩ := by simpa only [code, dite_eq_left hW, dite_eq_left hW'] using he
    _ = W'.vert j := congrArg W'.vert hj'
private theorem pull_substitute_of_code_eq {N : ℕ} {W W' : FanWalk N} (hc : W.code = W'.code)
    {i : Fin (W.nEdge + 1)} {j : Fin (W'.nEdge + 1)} (hij : i.val = j.val)
    (B : NewtonBackground) (left right : ℝ → PhasePoint) (x : Fin N → PhasePoint) (t : ℝ) :
    W.pull_substitute B left right (fun l => x l.1) i t =
      W'.pull_substitute B left right (fun l => x l.1) j t := by
  have hi : W.IsInternal i ↔ W'.IsInternal j := by
    simp only [IsInternal, hij, nEdge_eq_of_code_eq hc]
  by_cases h : W.IsInternal i
  · simp [pull_substitute, h, hi.mp h, pull_internal_vert_eq_of_code_eq hc hij h]
  · have h' : ¬ W'.IsInternal j := by rwa [← hi]
    simp [pull_substitute, h, h', hij]

theorem pull_hitTest_of_code_eq {N : ℕ} {W W' : FanWalk N} (hc : W.code = W'.code)
    (B : NewtonBackground) (s b : ℝ) (left right : ℝ → PhasePoint) (x : Fin N → PhasePoint)
    (h : (fun l : W.sampleLabels => x l.1) ∈ W.pull_hitTest B s b left right) :
    (fun l : W'.sampleLabels => x l.1) ∈ W'.pull_hitTest B s b left right := by
  intro j
  have hn := nEdge_eq_of_code_eq hc
  let i : Fin W.nEdge := ⟨j.val, by rw [hn]; exact j.isLt⟩
  obtain ⟨t, ht, hhit⟩ := h i
  exact ⟨t, ht, by rwa [pull_substitute_of_code_eq hc (i := i.castSucc) (j := j.castSucc) rfl,
    pull_substitute_of_code_eq hc (i := i.succ) (j := j.succ) rfl] at hhit⟩

end FanWalk


end CoulombR3.Section2
