import NewtonI.Tree.Branch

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

variable {N a i₀ m : ℕ} {T U : ℝ} {f : ℕ → ℝ}

lemma split_clock (t : 0 ≤ T) (b : ∀ i < N, f i ∈ Icc 0 T) (h : a < N) :
    pathVar N f ≤ pathVar a f + 2*T + pathVar (N-(a+1)) (fun i => f (a+1+i)) := by
  let d := fun i => |f i - f (i+1)|
  let k := min (a+1) (N-1)
  have l : a-1 ≤ k := by unfold k; omega
  have m : k ≤ N-1 := min_le_right .. 
  have w : (∑ i ∈ Finset.range k, d i) ≤ pathVar a f + 2*T := by
    rw [show k = a-1+(k-(a-1)) by omega,Finset.sum_range_add]
    apply add_le_add le_rfl
    apply (Finset.sum_le_card_nsmul _ _ T (fun i hi => ?_)).trans
    · rw [Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k-(a-1) ≤ 2 by unfold k; omega)) t
    have w := Finset.mem_range.mp hi
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (b _ (by omega)).1).trans (b _ (by omega)).2,
      (sub_le_self _ (b _ (by omega)).1).trans (b _ (by omega)).2⟩
  unfold pathVar
  change ∑ i ∈ Finset.range (N-1), d i ≤ _
  rw [show N-1 = k+(N-1-k) by omega,Finset.sum_range_add]
  apply add_le_add w
  rw [show N-1-k = N-(a+1)-1 by unfold k; omega]
  refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
  have r := Finset.mem_range.mp hi
  rw [show k = a+1 by unfold k; omega]
  simp only [d,add_assoc]

theorem parts {N m : ℕ} (t : 0 ≤ T) (u : 0 ≤ U) (b : ∀ i < N, f i ∈ Icc 0 T)
    (bad : Finset ℕ) (count : bad.card ≤ m)
    (clean : ∀ a k, a+k ≤ N → (∀ i < k, a+i ∉ bad) →
      pathVar k (fun i => f (a+i)) ≤ U*T) :
    pathVar N f ≤ ((m:ℝ)+1)*(U+4)*T := by
  by_cases e : (bad.filter (· < N)).Nonempty
  · let j := (bad.filter (· < N)).max' e
    have l : j ∈ bad ∧ j < N := Finset.mem_filter.mp (Finset.max'_mem _ e)
    have h := clean (j+1) (N-(j+1)) (by omega) (by
      intro i hi mem
      have a : j+1+i ≤ j := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨mem,by omega⟩)
      omega)
    have hj : (bad.erase j).card ≤ m-1 := by rw [Finset.card_erase_of_mem l.1]; omega
    have left := parts t u (N:=j) (m:=m-1) (fun i hi => b i (by omega)) (bad.erase j) hj
      (fun a k b₀ c => clean a k (by omega) (fun i hi z => c i hi (Finset.mem_erase.mpr ⟨by omega,z⟩)))
    have m1 := Finset.card_pos.mpr (show bad.Nonempty from ⟨_,l.1⟩)
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at left
    linarith only [left,h,split_clock t b l.2,t]
  have q := clean 0 N (by omega) (fun i hi n => e ⟨_,Finset.mem_filter.mpr ⟨n,by omega⟩⟩)
  simp only [zero_add] at q
  apply q.trans
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4)).trans
    (le_mul_of_one_le_left (by positivity) (by simp))) t
termination_by N
decreasing_by omega
end
end NewtonI.Tree

