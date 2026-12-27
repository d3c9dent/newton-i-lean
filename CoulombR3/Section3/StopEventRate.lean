import CoulombR3.Section3.StopInput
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

variable {u v : ∀ n : ℕ, State n → Prop}


open Start

lemma star_cost (F : ExtendedBackground) (ha : 0 < A) (b : ℝ) (k j : ℕ) {C : ℝ}
    (cp : 0 ≤ C) (strict : (k:ℝ) < (j:ℝ)*(3*(1+b)/2)) :
    Decay (fun n => ENNReal.ofReal ((n:ℝ)^k * (C * chance F n A b ^ j))) := by
  have u := (pay_nn F ha).2
  have f : 0 ≤ 3 * payTail F A := by positivity
  refine (Decay.power (mul_nonneg cp (pow_nonneg f j)) (sub_pos.mpr strict)).mono ?_
  have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℕ)] with n l p
  have pn : 0 < (n:ℝ) := by positivity
  have a : 1 ≤ Real.sqrt (Real.log n) := Real.one_le_sqrt.mpr l
  have c : 3 * payTail F A / Real.sqrt (Real.log n) ≤ 3 * payTail F A :=
    div_le_self f a
  apply ENNReal.ofReal_le_ofReal
  unfold chance
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c j) (by positivity))
      cp) (by positivity)).trans_eq ?_
  rw [←Real.rpow_natCast (n:ℝ) k,←Real.rpow_mul_natCast pn.le,
    show -(j*(3*(1+b)/2)-k:ℝ) = k + -(3*(1+b)/2)*j by ring,Real.rpow_add pn]
  ring

lemma start_fee (F : ExtendedBackground) (ha : 0 < A) (bp : 0 < b)
    {σ : ℝ} (hs : σ ≤ 1/10) : Decay (fun n => ENNReal.ofReal (eventFee F n A b σ)) := by
  have a := star_cost F ha b 3 2 zero_le_one (by push_cast;linarith)
  have d := star_cost F ha (1-3*σ) 2 1 zero_le_one (by push_cast;linarith)
  have e := star_cost F ha heavy 4 3 (by norm_num : (0:ℝ) ≤ 3) (by norm_num [heavy])
  simpa only [eventFee,one_mul,pow_one] using a.plus (d.plus e)

theorem start_rate (F : ExtendedBackground) (p : LocalTestParams) {δ : ℝ}
    (ha : 0 < A) (hb : 0 < b) (hδ : 0 < δ) (hd : δ ≤ 1/10) (k : ℕ) :
    High F (fun _ => Outcome F p A b δ k) := by
  obtain ⟨b₀,_,t⟩ := barrier_range p hb
  exact ((start_fee F ha b₀ t).add (Decay.power (graphFee_pos k).le hδ)).mono
    (failure_bound F p ha hb hd k)

end
end CoulombR3.Section3.Stop
