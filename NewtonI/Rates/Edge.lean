import NewtonI.Run.Success
import CoulombR3.Section4.RatesSingle

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Rates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8192
open scoped NewtonI.Descent
open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open NewtonI.Tree
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B T b κ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {I : Initial} {ht : 0 < T} {hT : T ≤ I.T₀}

open CoulombR3.Section3.Stop (Decay)
open SimpleGraph
open Physical.Prefix
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




open CoulombR3.Section4.Rates (singleton_mass twice_pairs edgeConst)

def row (P : Trial A) (i : Fin A.n) := ∑ j ∈ Finset.univ.erase i, P.w i j

lemma top_le_row (P : Trial A) (i : Fin A.n) : P.topW i ≤ row P i :=
  Finset.single_le_sum (f:=P.w i) (fun _ _ => P.wn _ _)
    (Finset.mem_erase.mpr ⟨P.k_ne i,Finset.mem_univ _⟩)

/-- The singleton stamp calculation applies at either sign. In particular there
is no need to compare distinguished sets for separate histories here. -/
lemma edge_cost {r : Trial.Ranks} (ctrl : P.rankControl r c B) (dp : 0 < c) :
    (∑ i, P.topW i) ≤ edgeConst c * P.N^(1+r.δ) := by
  have lg : 1 ≤ Real.log P.N := (one_lt_log_of_three_le P.P.sample).le
  have u := singleton_mass c B (Real.log P.N) (P.marked r.ν)
    (Real.rpow_pos_of_pos P.nn r.ζ) (fun e => (P.event_pos e).le) P.part_nn P.part_sum
  have b (j : ℕ) (h : j ≤ 1) :
      rankSum (P.marked r.ν) (P.paperWeight r c B) j ≤ P.N^(1+r.δ) := by
    have v := r.range.2.1
    refine (ctrl j (by omega)).trans (Real.rpow_le_rpow_of_exponent_le P.one ?_)
    have anti : StrictAnti (rankThreshold r.K r.δ) := strictAnti_nat_of_succ_lt
      fun x => sub_pos.mp (rank_step29 r.hk r.hd r.hu x).1
    exact (anti.antitone (Nat.zero_le j)).trans_eq (by simp [rankThreshold])
  have exp : Real.exp (1/(c^2*Real.log P.N)) ≤ Real.exp (1/c^2) :=
    Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right
      (sq_nonneg _) lg))
  refine (Finset.sum_le_sum (fun i _ => top_le_row P i)).trans ?_
  unfold row
  rw [twice_pairs _ P.ws]
  have id (p : CoulombR3.Section4.Rates.Pair A.n) : P.w p.val.1 p.val.2 =
      P.eventW (CoulombR3.Section4.Rates.Pair.name p) := (P.event_pair p.property.ne).symm
  simp_rw [id]
  refine le_trans (mul_le_mul_of_nonneg_left (u.trans
    (mul_le_mul_of_nonneg_left (add_le_add (b 0 (by decide)) (b 1 le_rfl)) (Real.exp_nonneg _)))
    (by norm_num)) ?_
  unfold edgeConst
  nlinarith only [mul_le_mul_of_nonneg_right exp (Real.rpow_nonneg P.nn.le (1+r.δ))]


end
end NewtonI.Rates

