import NewtonI.Anchor.Budget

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
def extra (bg : Background) (N : ℝ) (slowMode : Bool) :=
  if slowMode then bonus bg N else 1

def due (bg : Background) (b N : ℝ) (slowMode : Bool) :=
  wallet bg b ^ 18 * extra bg N slowMode * primary N

namespace Stable
variable (a : Stable bg P)
include a

lemma ordinary_fee :
    ordinaryFee A.D.B (depth P) (slack bg A) ≤ wallet bg A.b ^ 18 :=
  a.funds.ordinary.trans (pow_le_pow_left₀ a.funds.wp.le (wallet_slack ..) _)

lemma ordinary_fits (e : Edge A.n) :
    4 * (ordinaryFee A.D.B (depth P) (slack bg A) * primary P.N) * (121+slack bg A) < P.G.Q e := by
  let U := wallet bg A.b
  have g : 10^12 ≤ U := a.large
  have j : 1 ≤ U := by linarith
  have f : 121+slack bg A ≤ U^2 := by
    have h : slack bg A ≤ U := wallet_slack .. 
    nlinarith only [g,h,mul_le_mul_of_nonneg_right g (zero_le_one.trans j)]
  have h : 0 ≤ ordinaryFee A.D.B (depth P) (slack bg A) := by
    unfold ordinaryFee fast startFee;positivity [a.funds.wp,A.D.B.hL0]
  have p : 0 ≤ primary P.N := Real.rpow_nonneg P.nn.le _
  calc
    _ ≤ U * (U^18 * primary P.N) * U^2 := by
      have d : 4 ≤ U := by linarith
      have q := a.ordinary_fee
      have l := a.funds.wp
      exact mul_le_mul (mul_le_mul d (mul_le_mul_of_nonneg_right q p)
        (mul_nonneg h p) (zero_le_one.trans j)) f (by positivity)
        (mul_nonneg (zero_le_one.trans j) (mul_nonneg (pow_nonneg (zero_le_one.trans j) _) p))
    _ = U^21 * primary P.N := by ring
    _ < _ := a.bill'.trans_le (by rw [neg_div];exact P.G.Q_lower e)

lemma slow_fee (p : P.passing e) (b : P.G.fuse P.L e) :
    slowFee A.D.B (depth P) (P.arc a.stop p) ≤ wallet bg A.b ^ 18 * bonus bg P.N := by
  have f : P.N * (P.arc a.stop p).Q^3 ≤ bonus bg P.N := by
    rw [P.arc_Q,bonus,← a.coeff]
    exact P.G.fuse_cube P.L b
  have t : (P.arc a.stop p).θ ≤ depth P := by rw [P.arc_theta]; exact P.penetration a.stop p
  exact (a.funds.bound_slow a.bonus_one f rfl t).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.funds.wp.le (wallet_slack ..) _)
      (zero_le_one.trans a.bonus_one))

lemma slow_fits (p : P.passing e) (b : P.G.fuse P.L e) :
    4 * (slowFee A.D.B (depth P) (P.arc a.stop p)*primary P.N) < (P.arc a.stop p).p := by
  have j : 1 ≤ wallet bg A.b := by linarith only [a.large]
  rw [←mul_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ primary P.N from
    Real.rpow_nonneg P.nn.le _)) (a.bill.1.trans_le (a.slow_radius p b))
  refine le_trans (mul_le_mul_of_nonneg_left (a.slow_fee p b) (by norm_num : (0:ℝ) ≤ 4)) ?_
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans a.bonus_one)
  rw [show 21 = (3:ℕ)+18 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right ((show 4 ≤ wallet bg A.b by linarith only [a.large]).trans
    (le_self_pow₀ j (by decide))) (pow_nonneg (zero_le_one.trans j) _)

lemma binary_fee : binaryFee A ≤ wallet bg A.b ^ 18 * bonus bg P.N := by
  have j : 1 ≤ wallet bg A.b := by linarith only [a.large]
  have u := zero_le_one.trans j
  have k : 7 + 3*A.b^A.p ≤ wallet bg A.b ^ 2 := by
    linarith only [a.tube,a.large,mul_le_mul_of_nonneg_right a.large u]
  unfold binaryFee
  apply le_trans (mul_le_mul k (a.work.trans (wallet_mono bg A.b1)) (Real.exp_pos _).le (sq_nonneg _))
  rw [←pow_succ]
  exact (pow_le_pow_right₀ j (by decide : 2+1 ≤ (18:ℕ))).trans
    (le_mul_of_one_le_right (pow_nonneg u _) a.bonus_one)
end Stable

end
end NewtonI.Anchor

