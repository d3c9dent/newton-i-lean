import CoulombR3.Section3.SpreadPoint
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume Lag
variable {B : ExtendedBackground} {L : RoughSpatialField}
  {data : RoughFieldData B.Tbar B.T}
  {T R a A d b C r u s D₁ p q t W U Q : ℝ} {z : PhasePoint} {j : RoughPin} {K : ℝ≥0∞}

variable {c M₁ : ℝ} {ρ : RoughPin → ℝ≥0∞}

lemma Sample.lost (h : Sample N c R T a A) (p : N⁻¹ ≤ boxScaleP0 N d)
    (b : boxScaleP0 N d ≤ 1) :
    Fits N R T a (fee N T a A R) (bridge N d R a T) := by
  rintro ⟨t,z⟩ j
  have m : (t,z) ∈ FreePin.box a T (R+4) := by by_contra v; simp [bridge,v] at j
  let p₀ := boxScaleP0 N d + ‖z.1‖
  let q₀ := bridgeScale N d R z
  have h₁ : ‖z.1‖ ≤ (1+(R+4))*(R+4) := by
    simpa [FreePin.B,FreePin.ball] using m.2.1
  have h₂ : ‖z.2‖ ≤ R+4 := by simpa [FreePin.ball] using m.2.2
  have r := h.rad
  have hp := boxScaleP0_pos (d:=d) h.pn
  have gp : 0 < p₀ := by unfold p₀; positivity
  have gq : 0 < q₀ := bridgeScale_pos h.pn .. 
  have pmax : p₀ ≤ tall R := by unfold p₀ tall; nlinarith
  have qmax : q₀ ≤ tall R := by
    have f : N^(-(1/3:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h.one (by norm_num)
    have g := h.height
    exact max_le (h₂.trans g) (max_le (by linarith) ((div_le_self gp.le (by linarith : 1 ≤ R+4)).trans pmax))
  have sm : N^(-3:ℝ) ≤ p₀ := by
    unfold p₀
    refine le_trans ?_ (p.trans (le_add_of_nonneg_right (norm_nonneg _)))
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le h.one; norm_num
  have l : N^(-(1/3:ℝ)) ≤ q₀ := (le_max_left ..).trans (le_max_right ..)
  refine ⟨m.1,p₀,q₀,⟨sm,pmax.trans h.fits⟩,⟨h.floor.trans l,qmax.trans h.fits⟩,
    l,qmax,?_,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ (by linarith : 0 < R+4)).mp ((le_max_right ..).trans (le_max_right ..))
  · rw [box_mem]
    exact ⟨(le_add_of_nonneg_left hp.le).trans (le_mul_of_one_le_left gp.le (by linarith)),
      (le_max_left ..).trans (le_mul_of_one_le_left gq.le (by linarith))⟩
  rw [bridge,ite_eq_left m]
  apply ENNReal.ofReal_le_ofReal
  have zr := reach_nn (t,z)
  have lp := log_pos_of_three_le h.big
  have w : p₀ ≤ boxScaleP0 N d + bridgeReach (t,z) := add_le_add le_rfl (reach_pos (t,z))
  have low := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ gp.le w 3) lp.le) gq.le
  refine (inv_anti₀ (by positivity) low).trans ?_
  rw [←one_div,mul_assoc]
  exact div_le_div₀ (zero_le_one.trans h.paid) h.paid (by positivity)
    (le_mul_of_one_le_left (by positivity) (one_lt_log_of_three_le h.big).le)

end
end CoulombR3.Section3.Spread
