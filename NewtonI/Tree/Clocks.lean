import NewtonI.Tree.Variation

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

open Restoration (linkAt no_repeat)

/-- Coordinates not integrated in this slice are set to zero. -/
def pad (q : Branch H) (v : Times q) : PairId A.n → ℝ :=
  Function.extend (TreeVolume.label q) v (fun _ => 0)

lemma pad_at (v : Times q) (e : Ed q) : pad q v (TreeVolume.label q e) = v e :=
  (label_injective q).extend_apply _ _ e

lemma pad_kept (u : PairId A.n → ℝ) {e : Sym2 H.verts} (m : e ∈ q.tree.edgeSet) :
    pad q (project q u) (embedEdge H e) = u (embedEdge H e) :=
  pad_at _ (⟨_,m⟩ : Ed q)

def TrackTree (q : Branch H) (T : ℝ) (u : PairId A.n → ℝ) (U : ℝ) :=
  ∀ (k : ℕ) (v : ℕ → H.verts), InjOn v (Iic k) → (∀ i < k, q.tree.Adj (v i) (v (i+1))) →
      pathVar k (fun i => clock H u (linkAt v i)) ≤ U*T

lemma tree_to_all (f : Frame p q) (h : p.Valid bg P) (x : H.verts)
    (tr : TrackTree q A.T u (baseTrack bg Mp ch.B))
    (cap : ∀ e ∈ H.edgeSet, u e ≤ A.T) :
    Pins.Tracks H A.T u (trackCost bg Mp ch.B) := by
  intro k v inj adj
  have hab (i : ℕ) (hi : i ≤ k) (hk : 0 < k) : v i ∈ H.verts := by
    rcases i with _|i
    · exact H.edge_vert (adj _ hk)
    exact H.edge_vert (adj i (by omega)).symm
  have pos : 0 ≤ baseTrack bg Mp ch.B := by
    unfold baseTrack Pins.variationCap
    linarith only [ch.hB,Nat.cast_nonneg (α:=ℝ) (clockBudget bg Mp)]
  by_cases hk : 0 < k
  · let w : ℕ → H.verts := fun i => if hi : i ≤ k then ⟨v i,hab _ hi hk⟩ else x
    have eq (i : ℕ) (hi : i ≤ k) : (w i).val = v i := by simp [w,hi]
    have ni : InjOn w (Iic k) := by
      intro i hi j hj e
      exact inj hi hj (by rw [← eq i hi,← eq j hj,e])
    let bad := (Finset.range k).filter (fun i => linkAt w i ∈ p.L.toFinset)
    have cnt : bad.card ≤ 2*(Gcut bg) :=
      (Finset.card_le_card_of_injOn (linkAt w)
        (fun i m => (Finset.mem_filter.mp m).2)
        ((no_repeat ni).mono (Finset.filter_subset _ _))).trans
        ((List.toFinset_card_le (l:=p.L)).trans h.2.2.2.2.2.1.le)
    let φ i := max (u s(v i,v (i+1))) 0
    have b (i : ℕ) (hi : i < k) : φ i ∈ Icc 0 A.T :=
      ⟨le_max_right ..,max_le (cap _ (adj i hi)) A.D.B.hT.le⟩
    have clean (a z : ℕ) (az : a+z ≤ k) (good : ∀ i < z, a+i ∉ bad) :
        pathVar z (fun i => φ (a+i)) ≤ baseTrack bg Mp ch.B*A.T := by
      let g i := w (a+i)
      have j : InjOn g (Iic z) := by
        intro i hi l hl e
        change i ≤ z at hi
        change l ≤ z at hl
        exact Nat.add_left_cancel (ni (show a+i ≤ k by omega) (show a+l ≤ k by omega) e)
      have y (i) (hi : i < z) : q.tree.Adj (g i) (g (i+1)) := by
        apply f.below
        rw [f.forest]
        change s(g i,g (i+1)) ∈ p.U.edgeSet
        rw [PinLedger.Plan.U,edgeSet_deleteEdges]
        constructor
        · change H.Adj (w (a+i)).val (w (a+(i+1))).val
          rw [eq _ (by omega),eq _ (by omega),← add_assoc]
          exact adj _ (by omega)
        · intro m
          exact good i hi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            List.mem_toFinset.mpr m⟩)
      apply le_trans _ (tr z g j y)
      refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
      have b := Finset.mem_range.mp hi
      change |φ (a+i) - φ (a+(i+1))| =
        |max (u s((g i).val,(g (i+1)).val)) 0 - max (u s((g (i+1)).val,(g (i+1+1)).val)) 0|
      simp only [φ,g,eq _ (show a+i ≤ k by omega),eq _ (show a+(i+1) ≤ k by omega),
        eq _ (show a+(i+(1+1)) ≤ k by omega),add_assoc]
    have price := parts A.D.B.hT.le pos b bad cnt clean
    push_cast at price
    exact price
  rw [show k=0 by omega]
  simp only [pathVar,Nat.zero_sub,Finset.range_zero,Finset.sum_empty]
  exact mul_nonneg (pos.trans (track_le bg Mp ch.B ch.hB)) A.D.B.hT.le
end
end NewtonI.Tree

