import CoulombR3.Section3.StopTrial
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


/-- Polynomial upper bounds for outer measures. The same rules work on
measurable events and for arbitrary choices of stopping observations. -/
def Decay (u : ℕ → ℝ≥0∞) : Prop :=
  ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop, u n ≤ ENNReal.ofReal (C*(n:ℝ)^(-d))

namespace Decay
variable {p₁ p₂ : ℕ → ℝ≥0∞} {f₁ f₂ : ℕ → ℝ} {C d : ℝ}

lemma mono (a : Decay p₁) (v : ∀ᶠ n in atTop, p₂ n ≤ p₁ n) : Decay p₂ := by
  obtain ⟨C,d,l,h,u⟩ := a
  exact ⟨C,d,l,h,(v.and u).mono fun _ t => t.1.trans t.2⟩

lemma power (cp : 0 ≤ C) (dp : 0 < d) :
    Decay (fun n => ENNReal.ofReal (C * (n:ℝ)^(-d))) :=
  ⟨C,d,cp,dp,Eventually.of_forall fun _ => le_rfl⟩

lemma unit (dp : 0 < d) : Decay (fun n => ENNReal.ofReal ((n:ℝ)^(-d))) := by
  simpa only [one_mul] using power (zero_le_one' ℝ) dp

lemma add (a : Decay p₁) (b : Decay p₂) : Decay (fun n => p₁ n+p₂ n) := by
  obtain ⟨C,d,l,h,u⟩ := a
  obtain ⟨D,e,k,j,v⟩ := b
  refine ⟨C+D,min d e,add_nonneg l k,lt_min h j,?_⟩
  filter_upwards [u,v,eventually_ge_atTop 1] with n x y m
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast m
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (x.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le pn (neg_le_neg (min_le_left ..))) l)))
    (y.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le pn (neg_le_neg (min_le_right ..))) k)))

lemma plus (a : Decay (fun n => ENNReal.ofReal (f₁ n)))
    (b : Decay (fun n => ENNReal.ofReal (f₂ n))) :
    Decay (fun n => ENNReal.ofReal (f₁ n + f₂ n)) :=
  (a.add b).mono (Eventually.of_forall fun _ => ENNReal.ofReal_add_le ..)

lemma reciprocal (C : ℝ) : Decay (fun n => ENNReal.ofReal (C / (n:ℝ))) := by
  refine (power (abs_nonneg C) zero_lt_one).mono (Eventually.of_forall fun n => ?_)
  rw [Real.rpow_neg (Nat.cast_nonneg n),Real.rpow_one,div_eq_mul_inv]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

lemma exponential (gp : 0 < γ) : Decay (fun n => ENNReal.ofReal (Real.exp (-((n:ℝ)^γ)))) := by
  refine (unit gp).mono ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
  rw [Real.exp_neg,Real.rpow_neg (Nat.cast_nonneg n)]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
    (show (n:ℝ)^γ ≤ Real.exp ((n:ℝ)^γ) by linarith [Real.add_one_le_exp ((n:ℝ)^γ)]))

lemma limit (a : Decay p₁) : Tendsto p₁ atTop (𝓝 0) := by
  obtain ⟨C,d,_,pos,h⟩ := a
  have t := ((tendsto_rpow_neg_atTop pos).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at t
  have u := (ENNReal.continuous_ofReal.tendsto 0).comp t
  rw [ENNReal.ofReal_zero] at u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun _ => bot_le) h
end Decay

lemma plain_decay (h : PlainBound r B A D₀ Z M₀)
    (E : ∀ n, Set (State n))
    (v : ∀ᶠ n : ℕ in atTop, ∃ w : Observation r B A D₀ Z M₀ n, E n ⊆ w.crossing) :
    Decay (fun n => samples B (Fin n) (E n)) := by
  obtain ⟨C,l,u⟩ := h
  refine (Decay.power l (margin_pos r)).mono ?_
  filter_upwards [u,v] with n bill q
  obtain ⟨w,d⟩ := q
  exact (measure_mono d).trans (bill w)

end
end CoulombR3.Section3.Stop
