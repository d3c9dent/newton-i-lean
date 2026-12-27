import CoulombR3.Section3.StopHigh
import CoulombR3.Section2.FanPacking
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal
variable {P : GroupSystem n} {r : Coordinates.Range} {B : ExtendedBackground}
  {A D₀ Z : ℝ} {H : Full n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
  {f : Sym2 (Fin n) → LocalEdge P} {M₀ : ℕ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat
variable {p : LocalTestParams} {y : State n}

open PrefixMass
variable {s t : ℝ} {e : LocalEdge P}

open TreeVolume
variable {b β γ c : ℝ}

lemma exp_small (h : 0 < γ) :
    Tendsto (fun n : ℕ => Real.exp (-((n:ℝ)^γ))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop))

lemma dyadic_count (h : 1 < n) (p : 0 < γ) (q : γ < 1/20) : dyadicScaleCount n γ ≤ n := by
  have s : 1 < (n:ℝ) := by exact_mod_cast h
  have a : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have v := Real.log_pos s
  have t : γ * Real.log n / Real.log 2 ≤ (n:ℝ)-1 :=
    (div_le_iff₀ a).mpr ((mul_comm ..).le.trans (mul_le_mul
      (Real.log_le_sub_one_of_pos (by linarith : (0:ℝ)<n)) (by linarith [Real.log_two_gt_d9])
        p.le (by linarith)))
  have b := (Nat.floor_le (by positivity : 0 ≤ γ * Real.log n / Real.log 2)).trans t
  unfold dyadicScaleCount
  exact_mod_cast (le_sub_iff_add_le.mp b)

lemma probe_law (B : ExtendedBackground) (β : ℝ) (p : 0 < γ) (q : γ < 1/20) :
    ∃ c, 0 < c ∧ High B (fun _ => probed B β γ c) := by
  obtain ⟨c,h,l,v⟩ := proposition_1_3.{0} B.toVlasovBackground (bulkKStar β) γ p q
  refine ⟨c,h,High.success (Decay.exponential p) ?_⟩
  filter_upwards [eventually_ge_atTop l,eventually_gt_atTop (1:ℕ)] with n m e
  exact v n m (trial B n) _ (dyadic_count e p q) _ (dyadicScale_mem_scaleRange e p.le)

lemma apart_law (B : ExtendedBackground) : High B (fun _ => apart) := by
  obtain ⟨C,_,l,u⟩ := proposition_bulk_initial_separation.{0} B.toVlasovBackground
  apply High.realBound (Decay.reciprocal C)
  filter_upwards [eventually_ge_atTop l] with n h
  refine le_trans (measureReal_mono ?_) (u n h (trial B n))
  intro y m
  change ¬∀ i j, i ≠ j → 1/(n:ℝ) ≤ ‖(y i).1 - (y j).1‖ at m
  push Not at m
  exact m

lemma packing_law (B : ExtendedBackground) : ∃ M₀ : ℕ,
    ∀ A C : ℝ, 0 < A → 0 < C → High B (fun _ => packed B A C M₀) := by
  obtain ⟨M₀,C,_,v⟩ := proposition_2_2_fan_packing.{0} B
  refine ⟨M₀,?_⟩
  intro A D a d
  obtain ⟨l,_,z⟩ := v A D a d
  have t := ((Decay.unit (by norm_num : (0:ℝ)<2)).plus
    (Decay.exponential gamma0_pos)).plus (Decay.reciprocal C)
  refine High.success t ?_
  filter_upwards [eventually_ge_atTop l] with n m
  exact z n m (trial B n)

end
end CoulombR3.Section3.Stop
