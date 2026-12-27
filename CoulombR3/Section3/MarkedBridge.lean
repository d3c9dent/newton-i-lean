import CoulombR3.Section3.MarkedReach
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment
open Spread VelocityTest Anchor Reduction Coordinates


variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

variable {z z' : PhasePoint} {a₀ b₀ bM W' J₁ d' η : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {o : Option (LocalEdge P)}
    {w₀ : ℝ≥0∞} {j₀ : RoughPin}
open Residence
namespace Paper

lemma bound_q (pn : 0 < N) (r : 1 ≤ R) (high : boxScaleP0 N d ≤ N^(-(1/3:ℝ)))
    (l : N^(-(1/3:ℝ)) ≤ q) (u : ‖z.1‖+‖z.2‖ ≤ M*q) (ht : -1 ≤ t)
    (c : ‖z' - Restoration.castPin t z‖ ≤ 2*boxScaleP0 N d) :
    bridgeScale N d R z' ≤ (M+3)*q := by
  have a : ‖z'.1‖ ≤ 2*boxScaleP0 N d + ‖(Restoration.castPin t z).1‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add ((norm_fst_le _).trans c) le_rfl)
  have b : ‖z'.2‖ ≤ 2*boxScaleP0 N d + ‖z.2‖ :=
    (norm_le_norm_sub_add z'.2 z.2).trans (add_le_add ((norm_snd_le _).trans c) le_rfl)
  have v : ‖(Restoration.castPin t z).1‖ ≤ M*q := by
    have h : |min t 0| ≤ 1 := abs_le.mpr ⟨le_min ht (by norm_num),(min_le_right ..).trans zero_le_one⟩
    refine (norm_add_le ..).trans ((add_le_add le_rfl ?_).trans u)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  have p := boxScaleP0_pos (d:=d) pn
  have x := norm_nonneg z.1
  have y := norm_nonneg z.2
  refine max_le (by linarith) (max_le (by linarith) ?_)
  refine (div_le_self (by positivity) (by linarith : 1 ≤ R+4)).trans ?_
  linarith

lemma bridge_point (h : Sample N a₀ R T a A) (low : N⁻¹ ≤ boxScaleP0 N d)
    (high : boxScaleP0 N d ≤ N^(-(1/3:ℝ))) (ht : -1 ≤ t)
    (c : ‖z' - Restoration.castPin t z‖ ≤ 2*boxScaleP0 N d)
    (live : bridge N d R a T (t,z') ≠ 0) :
    Point N R (fee N T a A R) (driftRadius N d (t,z')) (bridgeScale N d R z')
      (t,z') (bridge N d R a T (t,z')) := by
  have m : (t,z') ∈ FreePin.box a T (R+4) := by by_contra v; simp [bridge,v] at live
  have h₁ : ‖z'.1‖ ≤ (1+(R+4))*(R+4) := by
    simpa [FreePin.B,FreePin.ball] using m.2.1
  have h₂ : ‖z'.2‖ ≤ R+4 := by simpa [FreePin.ball] using m.2.2
  let p := driftRadius N d (t,z')
  let q := bridgeScale N d R z'
  have r := h.rad
  obtain ⟨_,_,pq,x,v⟩ := reach_estimates h.one r high ht c
  have pp := boxScaleP0_pos (d:=d) h.pn
  have zp := reach_nn (t,z')
  have hp : 0 < p := add_pos_of_pos_of_nonneg pp zp
  have gq : 0 < q := bridgeScale_pos h.pn .. 
  have f : N^(-(1/3:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h.one (by norm_num)
  have b := high.trans f
  have pmax : p ≤ tall R := by
    unfold p driftRadius bridgeReach tall
    dsimp only
    rw [add_max]
    have w := mul_le_of_le_one_left (norm_nonneg z'.2) (min_le_left 1 |min t 0|)
    exact max_le (by nlinarith) (by nlinarith)
  have qmax : q ≤ tall R := by
    have g := h.height
    refine max_le (h₂.trans g) (max_le (by linarith) ?_)
    have nn := norm_nonneg z'.1
    exact (div_le_self (by positivity) (by linarith : 1 ≤ R+4)).trans (by unfold tall;nlinarith)
  have sm : N^(-3:ℝ) ≤ p := by
    refine le_trans ?_ (low.trans (le_add_of_nonneg_right zp))
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le h.one; norm_num
  have l : N^(-(1/3:ℝ)) ≤ q := (le_max_left ..).trans (le_max_right ..)
  refine ⟨⟨sm,pmax.trans h.fits⟩,⟨h.floor.trans l,qmax.trans h.fits⟩,l,qmax,pq,?_,?_⟩
  · rw [Lag.box_mem]
    exact ⟨x.trans (le_mul_of_one_le_left hp.le (by linarith)),
      v.trans (le_mul_of_one_le_left gq.le (by linarith))⟩
  rw [bridge,ite_eq_left m]
  apply ENNReal.ofReal_le_ofReal
  change (Real.log N*p^3*q)⁻¹ ≤ _
  rw [←one_div,mul_assoc]
  exact div_le_div₀ (zero_le_one.trans h.paid) h.paid (by positivity)
    (le_mul_of_one_le_left (by positivity) (one_lt_log_of_three_le h.big).le)

end Paper

end
end CoulombR3.Section3.TwoChords
