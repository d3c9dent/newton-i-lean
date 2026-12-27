import NewtonI.Plain.Mask
import CoulombR3.Section3.PlainBlocksCost

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}

open Counting (Tags core feasible)
variable {V : Type} [Fintype V] {D : SimpleGraph V} {m : ℕ} {W : Finset V}
  {x y : Tags D m} {U : ℝ}

def spread (W : Finset V) (w : D.edgeSet → Fin m → ℝ≥0∞) (e : D.edgeSet) (a b : Fin m) :=
  if erases W e.val then ((m:ℝ≥0∞)⁻¹ * w e a) else if a = b then w e a else 0

lemma spread_row (W : Finset V) (w : D.edgeSet → Fin m → ℝ≥0∞)
    (hm : 0 < m) (e : D.edgeSet) (a : Fin m) : ∑ b, spread W w e a b = w e a := by
  by_cases h : erases W e.val
  · have p : (m:ℝ≥0∞) ≠ 0 := by positivity
    simp only [spread,h,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel p (ENNReal.natCast_ne_top _),one_mul]
  simp [spread,h]

lemma spread_sum (W : Finset V) (w : D.edgeSet → Fin m → ℝ≥0∞) (hm : 0 < m)
    {L : ℝ} (hL : 2*U+3*W.card ≤ L) (ok : x ∈ feasible D m U) :
    ∏ e, w e (x e) = ∑ y ∈ feasible D m L, ∏ e, spread W w e (x e) (y e) := by
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · rw [← Fintype.prod_sum (fun e b => spread W w e (x e) b)]
    exact Finset.prod_congr rfl fun e _ => (spread_row W w hm e _).symm
  intro y _ h
  by_contra p
  have eq : ∀ e, ¬erases W e.val → x e = y e := by
    intro e he
    by_contra z
    exact p (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [spread,he,z]))
  exact h (mem_feasible _ _ _ ((Finset.mem_filter.mp (mask_forget ok eq)).2.trans hL))

lemma spread_bound (W : Finset V) (w : D.edgeSet → Fin m → ℝ≥0∞) (hm : 0 < m)
    {L : ℝ} (hL : 2*U+3*W.card ≤ L) {M : ℝ≥0∞}
    (all : ∀ e, ∑ a, w e a ≤ M) (each : ∀ e, ¬erases W e.val → ∀ a, w e a ≤ (m:ℝ≥0∞)⁻¹*M) :
    ∑ x ∈ feasible D m U, ∏ e, w e (x e) ≤
      M ^ Fintype.card D.edgeSet * ENNReal.ofReal (Counting.prob D m L) := by
  have j (e : D.edgeSet) (b : Fin m) : ∑ a, spread W w e a b ≤ (m:ℝ≥0∞)⁻¹*M := by
    by_cases h : erases W e.val
    · simp only [spread,h,ite_true,←Finset.mul_sum]
      exact mul_le_mul_right (all _) _
    simpa [spread,h] using each e h b
  rw [Finset.sum_congr rfl (fun x h => spread_sum W w hm hL h),Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ (((m:ℝ≥0∞)⁻¹*M)^Fintype.card D.edgeSet) ?_).trans_eq ?_
  · intro y _
    refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
    rw [← Fintype.prod_sum (fun e a => spread W w e a (y e))]
    exact (Finset.prod_le_prod (fun e _ => j e (y e))).trans_eq (by simp)
  rw [prob_value,div_eq_mul_inv,←inv_pow,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,nsmul_eq_mul,mul_pow]
  ac_rfl

end
end NewtonI.Plain

