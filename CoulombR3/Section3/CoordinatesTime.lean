import CoulombR3.Section3.CoordinatesTrips
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync
variable {H : Full n} {τ : Pins.Times n} {D : Fin n → ℕ}
  {i j p : Fin n} {I : Fin n → Trip a} {W : (⊤ : SimpleGraph (Fin n)).Walk i j}


namespace Train

lemma total (W : (⊤ : SimpleGraph (Fin n)).Walk i j) (I : Fin n → Trip a) :
    totalTime I W.support = ∑ l ∈ Finset.range (W.length+1), (I (W.getVert l)).duration := by
  induction W with
  | nil => simp [totalTime]
  | cons e W ih =>
    rw [Walk.length_cons,Finset.sum_range_succ',Walk.support_cons]
    simp only [totalTime,List.map_cons,List.sum_cons,Walk.getVert_cons_succ,
      Walk.getVert_zero] at ih ⊢
    rw [ih,add_comm]

lemma length_le (r : Train H τ D W I) {C T : ℝ} (h : Pins.Tracks H T τ C)
    (s : a ≤ T) : totalTime I W.support ≤ (C+2)*T := by
  let f := fun l => max (τ s(W.getVert l,W.getVert (l+1))) 0
  have hv : pathVar W.length f ≤ C*T :=
    h W.length _ r.simple.getVert_injOn (fun l hl => (r.links l hl).1)
  have top (x) : (I x).duration ≤ T := by
    unfold Trip.duration
    rw [abs_le]
    constructor <;> linarith [(I x).left.1,(I x).left.2,(I x).right.1,(I x).right.2]
  have z (l) (hl : l+1 < W.length) :
      (I (W.getVert (l+1))).duration = |f l - f (l+1)| := by
    rw [Trip.duration,(r.links l (Nat.lt_trans (Nat.lt_succ_self _) hl)).2.2,
      (r.links (l+1) hl).2.1,abs_sub_comm]
    rfl
  rw [total,Finset.sum_range_succ']
  unfold pathVar at hv
  cases w : W.length with
  | zero =>
    have a := (I i).left.1.trans (I i).left.2
    rw [w] at hv
    simp at hv ⊢
    linarith [top i]
  | succ k =>
    rw [Finset.sum_range_succ]
    rw [w,Nat.succ_sub_one] at hv
    have m : (∑ l ∈ Finset.range k, (I (W.getVert (l+1))).duration) ≤ C*T := by
      exact (Finset.sum_congr rfl fun l hl => z l (by rw [w]; exact Nat.succ_lt_succ (Finset.mem_range.mp hl))).trans_le hv
    linarith [top (W.getVert (k+1)),top (W.getVert 0)]

lemma tail_free (r : Train H τ D W I) : i ∉ W.support.tail := by
  cases W with
  | nil => simp
  | cons e W =>
    have k := (Walk.isPath_def _).mp r.simple
    rw [Walk.support_cons,List.nodup_cons] at k
    exact k.1

end Train

end
end CoulombR3.Section3.Coordinates
