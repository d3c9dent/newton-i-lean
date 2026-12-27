import NewtonI.Plain.Paper
import CoulombR3.Section3.StopDecay

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Run
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 2000000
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
open NewtonI.Start (chance payTail eventFee heavy)

lemma powerCost (c : ℝ) {d : ℝ} (p : 0 < d) :
    Decay (fun n => ENNReal.ofReal (c * (n:ℝ)^(-d))) :=
  (Decay.power (abs_nonneg c) p).mono
    (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))

lemma start_pattern (F : NewtonBackground) (A b c : ℝ) (ha : 0 < A) (k j : ℕ)
    (strict : (k:ℝ) < (j:ℝ)*(3*(1+b)/2)) :
    Decay (fun n => ENNReal.ofReal (c*((n:ℝ)^k * chance F n A b ^ j))) := by
  have v := (Start.pay_nn F ha).2
  refine (powerCost (|c| *(3*payTail F A)^j) (sub_pos.mpr strict)).mono ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have t : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 1 ≤ Real.sqrt (Real.log n) := Real.one_le_sqrt.mpr (one_lt_log_of_three_le t).le
  have p : 0 < (n:ℝ) := by positivity
  apply ENNReal.ofReal_le_ofReal
  unfold chance
  rw [mul_pow,←Real.rpow_natCast (n:ℝ) k,←Real.rpow_mul_natCast p.le,
    show -(j*(3*(1+b)/2)-(k:ℝ)) = k + -(3*(1+b)/2)*j by ring,Real.rpow_add p]
  have f := div_le_self (by positivity : 0 ≤ 3*payTail F A) h
  apply le_trans (b:=|c| * ((n:ℝ)^(k:ℝ) * ((3 * payTail F A)^j *
    (n:ℝ)^(-(3*(1+b)/2)*(j:ℝ)))))
  · gcongr
    exact le_abs_self _
  exact le_of_eq (by ring)

lemma start_decay (F : NewtonBackground) (ch : FixedChoice bg err h₀) :
    Decay (Start.fee F bg err ch.A₀) := by
  have h := Start.cut_pos bg
  have u := (Start.cut_cost bg).2
  have q := start_pattern F ch.A₀ (Start.cut bg) 1 ch.hA 3 2 (by push_cast;linarith)
  have s := start_pattern F ch.A₀ (1-3*(testParams bg).sigma) 1 ch.hA 2 1 (by push_cast;linarith)
  have r := start_pattern F ch.A₀ Start.heavy 3 ch.hA 4 3 (by norm_num [Start.heavy])
  have t : Decay (fun n => ENNReal.ofReal (eventFee F n ch.A₀ (Start.cut bg)
      (testParams bg).sigma)) := by
    have t := q.plus (s.plus r)
    simp only [one_mul,pow_one] at t
    refine t.mono (Eventually.of_forall fun n => ?_)
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by unfold eventFee;ring))
  exact t.add ((powerCost _ ch.hRank).add (powerCost _ (half_pos (xi_pos bg h₀))))

lemma logCost (c : ℝ) {d : ℝ} (hd : 0 < d) :
    Decay (fun n => ENNReal.ofReal (c*Real.log n*(n:ℝ)^(-d))) := by
  refine (powerCost |c| (half_pos hd)).mono ?_
  filter_upwards [eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (half_pos hd)).bound (by norm_num : (0:ℝ)<1))]
    with n h u
  have p : 3 ≤ (n:ℝ) := by exact_mod_cast h
  have v := (log_pos_of_three_le p).le
  have l : Real.log n ≤ (n:ℝ)^(d/2) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg v,abs_of_nonneg (by positivity :
      0 ≤ (n:ℝ)^(d/2)),one_mul] using u
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ |c| * (n:ℝ)^(d/2) * (n:ℝ)^(-d) := by gcongr; exact le_abs_self _
    _ = _ := by rw [mul_assoc,←Real.rpow_add (by positivity),show d/2 + -d = -(d/2) by ring]

end
end NewtonI.Run

