import NewtonI.Anchor.Core

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval RealInnerProductSpace
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {N M R T S s t u v a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
  {B : NewtonBackground} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment
variable {Z₁ Z₂ : ℝ → Pair} {Y₀ τ Δ : ℝ} {z₁ : R3}
open CoulombR3.Section3.Anchor (Response bootstrap)
open Moment Passage
variable {U : Arc} {E Y L : ℝ}
variable {Z₀ : ℝ → Pair}
open Physical Physical.Trial
variable {A : Cover.Family} {P : Trial A} {i j k : Fin A.n} {e : Edge A.n}
open NewtonI.Timing NewtonI.Coordinates NewtonI.Seed
open scoped Sym2
variable {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {J : Full A.n} {n : ℕ}
variable {fixed slowMode : Bool}
open Predict (depth slack)
namespace Stable
variable (a : Stable bg P)
include a
lemma bill : wallet bg A.b ^ 21 * bonus bg P.N * primary P.N < P.N^(-(1:ℝ)/3-3*nu bg) ∧
    wallet bg A.b ^ 21 * bonus bg P.N * primary P.N ≤ secondary P.N := by
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith only [a.large]) a.pay 21)
    (show 0 ≤ bonus bg P.N from Real.rpow_nonneg P.nn.le _))
    (show 0 ≤ primary P.N from Real.rpow_nonneg P.nn.le _)
  unfold bonus primary at m
  rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn,←Real.rpow_add P.nn] at m
  refine ⟨m.trans_lt (Real.rpow_lt_rpow_of_exponent_lt a.one ?_),
    m.trans (Real.rpow_le_rpow_of_exponent_le P.one ?_)⟩
  all_goals push_cast;linarith only [nu_gap bg,mu_gap.2.1,mu_gap.2.2,nu_pos bg]

lemma bonus_one : 1 ≤ bonus bg P.N := Real.one_le_rpow a.one.le (by positivity [nu_pos bg])
lemma bill' : wallet bg A.b ^ 21 * primary P.N < P.N^(-(1:ℝ)/3) := by
  have k : 1 ≤ wallet bg A.b := by linarith [a.large]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (zero_le_one.trans (one_le_pow₀ k (n:=21))) a.bonus_one)
      (show 0 ≤ primary P.N from Real.rpow_nonneg P.nn.le _)) ?_
  exact a.bill.1.trans_le (Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [nu_pos bg]))

lemma seed : 2*primary P.N/A.S ≤ A.δ := by
  have j : 1 ≤ wallet bg A.b := by linarith [a.large]
  have l : A.b^(5*A.p) ≤ wallet bg A.b ^ 5 := by
    rw [Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg A.bp.le _) a.tube _
  have w : 2 * A.b^(5*A.p) ≤ wallet bg A.b ^ 21 := by
    refine (mul_le_mul (show 2 ≤ wallet bg A.b by linarith [a.large]) l
      (pow_nonneg A.bp.le _) (zero_le_one.trans j)).trans ?_
    rw [←pow_succ']
    exact pow_le_pow_right₀ j (by decide)
  rw [Cover.Family.δ,Tube.thickness,div_le_iff₀ A.D.hs,inv_mul_eq_div,
    le_div_iff₀ (pow_pos A.bp _),mul_right_comm]
  refine (mul_le_mul_of_nonneg_right w (show 0 ≤ primary P.N from Real.rpow_nonneg P.nn.le _)).trans ?_
  rw [A.scale]; exact a.bill'.le

lemma slow_radius (p : P.passing e) (y : P.G.fuse P.L e) :
    P.N^(-(1:ℝ)/3-3*nu bg) ≤ (P.arc a.stop p).p := by
  let U := P.arc a.stop p
  have m : U.m = P.N⁻¹ := rfl
  have h : U.θ ≤ P.N^nu bg := by
    rw [show U.θ = P.G.θ e from P.arc_theta a.stop p]
    exact (P.penetration a.stop p).trans (a.funds.small.trans ((wallet_slack ..).trans a.pay))
  have z : U.Q ≤ P.N^(-(1/3:ℝ)+nu bg) := by
    rw [show U.Q = P.G.Q e from P.arc_Q a.stop p,←a.coeff]
    exact y
  have v := P.nn
  have b := U.pp
  have r := U.QQ
  have u : 0 < U.θ := by unfold Arc.θ;positivity [U.mm]
  have i : U.p* (U.θ*U.Q^2) = P.N⁻¹ := by unfold Arc.θ;rw [m];field_simp
  apply (mul_le_mul_iff_left₀ (mul_pos (Real.rpow_pos_of_pos v (nu bg))
    (pow_pos (Real.rpow_pos_of_pos v (-(1/3:ℝ)+nu bg)) 2))).mp
  change _ ≤ U.p*_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul h (pow_le_pow_left₀ r.le z 2) (sq_nonneg _) (by positivity)) b.le)
  rw [i,←Real.rpow_mul_natCast v.le,←Real.rpow_add v,←Real.rpow_add v]
  rw [show (-(1:ℝ)/3-3*nu bg)+(nu bg+ (-(1/3:ℝ)+nu bg)*↑(2:ℕ)) = -1 by push_cast;ring,
    Real.rpow_neg_one]
end Stable

end
end NewtonI.Anchor

