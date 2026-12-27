import CoulombR3.Section3.KickConstants
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

namespace Kick
variable {e : LocalEdge P} {F : PulseProfile P e.left e.right} {s a N : ℝ} {l : LocalTestParams}

variable {p : RoughPin} {j₀ i₀ : Fin n} {R : ℝ} {K : KeplerSolution}

structure Prediction (B : ExtendedBackground) (P : GroupSystem n) (C : ℝ)
    (i j : Fin n) (p : RoughPin) : Prop where
  valid : p ∈ admitted P.N B.Tbar B.T C
  close : (∫ t in Ioc 0 P.t₁, ‖bulkPairForce P i j t - force P.N B.T p t‖) ≤ P.N^(-(1/8:ℝ))
  sep : ∀ t ∈ Icc 0 P.t₁, speed P.N p * |t-p.1| ≤ C*P.r i j t

lemma Prediction.reverse (x : Prediction B P C i₀ j₀ p) :
    Prediction B P C j₀ i₀ (flip p) := by
  refine ⟨flip_admitted x.valid,?_,?_⟩
  · have d (t) : bulkPairForce P j₀ i₀ t = -bulkPairForce P i₀ j₀ t := by
      rw [bulkPairForce,bulkPairForce,←neg_sub,negK,smul_neg]
    simp only [d,flip_force,Pi.neg_apply,neg_sub_neg,norm_sub_rev (force _ _ _ _)]
    exact x.close
  rw [flip_speed,P.r_symm j₀ i₀]
  exact x.sep

lemma prediction_error (l : Launch P.N B.T p K) (lo : 0 ≤ P.t₁) (fit : P.t₁ ≤ B.T)
    (err : (∫ t in (0:ℝ)..P.t₁,
      P.N⁻¹ * ‖coulombK (P.x i₀ t - P.x j₀ t) - coulombK (K.z t)‖) ≤ P.N^(-(1/8:ℝ))) :
    (∫ t in Ioc 0 P.t₁, ‖bulkPairForce P i₀ j₀ t - force P.N B.T p t‖) ≤ P.N^(-(1/8:ℝ)) := by
  rw [intervalIntegral.integral_of_le lo] at err
  apply le_trans _ err
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [bulkPairForce,l.force_eq,indicator_of_mem (Ioc_subset_Ioc le_rfl fit ht),
    ←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr P.hN)]

lemma token_width (hs : s ∈ Pins.domain B e) (hv : 1 ≤ R)
    (t : pin s ∈ Icc 0 P.t₁) (k : U.peak B e = some F)
    (a : P.r e.left e.right (pin s) + ‖P.vRel e.left e.right (pin s)‖ +
      (Real.sqrt (P.N * P.r e.left e.right (pin s)))⁻¹ ≤ R) :
    ‖(token P e.left e.right s).2.1‖ + ‖(token P e.left e.right s).2.2‖ ≤
      2*R*U.Cq*F.Q := by
  have r := (F.hq _ t).2
  rw [(U.peak_fits k).2.2.2.1] at r
  have f : -1 ≤ s :=
    (show (-1:ℝ) ≤ -P.pulseInitialWindow e.left e.right B.Tbar from neg_le_neg
      ((min_le_left ..).trans (B.hTbar_le.trans B.hT_le_one))).trans hs.1
  have y : |min s 0| ≤ 1 := abs_le.mpr
    ⟨le_min f (by norm_num),(min_le_right ..).trans zero_le_one⟩
  let X := P.r e.left e.right (pin s)
  let V := P.vRel e.left e.right (pin s)
  have xp : 0 ≤ X := (F.hsep _ t).le
  have x : X + ‖V‖ ≤ R * P.qScale e.left e.right (pin s) := by
    rw [GroupSystem.qScale,mul_min_of_nonneg _ _ (zero_le_one.trans hv),mul_one]
    have l : X+‖V‖ ≤ X+‖V‖+(Real.sqrt (P.N*X))⁻¹ :=
      le_add_of_nonneg_right (by positivity)
    exact le_min (l.trans a) (l.trans (le_mul_of_one_le_left (by positivity) hv))
  have b : ‖(token P e.left e.right s).2.1‖ ≤ X+‖V‖ := by
    refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) y
  change ‖_‖ + ‖V‖ ≤ _
  linarith only [b,x.trans (mul_le_mul_of_nonneg_left r (zero_le_one.trans hv)),xp]

end Kick

end
end CoulombR3.Section3.TreeVolume
