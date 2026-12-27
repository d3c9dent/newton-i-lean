import NewtonI.Anchor.Only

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
def radius (N D : ℝ) (fixed : Bool) := if fixed then N⁻¹ else N⁻¹/D^2
def Mild (P : Trial A) (e : Edge A.n) (fixed : Bool) :=
  fixed = true → P.G.θ e ≤ P.N^(-2*iota)

namespace Stable
variable (a : Stable bg P)
include a

lemma positive (fixed : Bool) : 0 < radius P.N (depth P) fixed := by
  unfold radius;split <;> positivity [P.nn,a.funds.dp]
lemma radius_le (fixed : Bool) : radius P.N (depth P) fixed ≤ P.N⁻¹ := by
  unfold radius
  split
  · exact le_rfl
  exact div_le_self (by positivity [P.nn]) (one_le_pow₀ (show 1 ≤ depth P by linarith [a.funds.low]))
lemma small_depth (w : Mild P e fixed) (d : P.G.θ e ≤ depth P) :
    2*radius P.N (depth P) fixed * P.G.θ e ≤ P.N⁻¹ := by
  have t := P.nn
  have p := a.funds.dp
  unfold radius
  split
  next f =>
    have r : 2 ≤ P.N^(2*iota) := by
      refine le_trans (show (2:ℝ) ≤ P.N^nu bg by linarith only [a.wide])
        (Real.rpow_le_rpow_of_exponent_le P.one ?_)
      have v := nu_gap bg
      norm_num [mu₁] at v
      norm_num [iota];linarith
    have l := w f
    rw [neg_mul,Real.rpow_neg t.le] at l
    calc
      _ ≤ 2*P.N⁻¹*(P.N^(2*iota))⁻¹ := mul_le_mul_of_nonneg_left l (by positivity)
      _ ≤ 2*P.N⁻¹*(2:ℝ)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) r) (by positivity)
      _ = P.N⁻¹ := by ring
  calc
    _ ≤ 2*(P.N⁻¹/depth P^2)*depth P := mul_le_mul_of_nonneg_left d (by positivity)
    _ ≤ P.N⁻¹ := by field_simp; linarith only [a.funds.low]

lemma passing (w : Mild P e fixed) (p : P.passing e) :
    2*radius P.N (depth P) fixed ≤ (P.arc a.stop p).p := by
  let U := P.arc a.stop p
  have m : U.m = P.N⁻¹ := rfl
  have h := a.small_depth w (P.penetration a.stop p)
  rw [← P.arc_theta a.stop p] at h
  change 2*radius P.N (depth P) fixed * U.θ ≤ P.N⁻¹ at h
  rw [Arc.θ,m] at h
  have g := U.pp
  have q := U.QQ
  have j := P.nn
  field_simp at h
  change _ ≤ U.p
  have v : U.Q^2 ≤ 1 := pow_le_one₀ q.le U.Q_one
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left v g.le])

lemma tiny (fixed : Bool) : radius P.N (depth P) fixed*A.b^20 ≤ A.S := by
  refine (mul_le_mul (a.radius_le _) (pow_le_pow_left₀ A.bp.le
    ((wallet_mono bg A.b1).trans a.pay) 20) (pow_nonneg A.bp.le _) (by positivity [P.nn])).trans ?_
  rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_neg_one,←Real.rpow_add P.nn,Cover.Family.S,A.scale,NewtonI.Pair.scale]
  apply Real.rpow_le_rpow_of_exponent_le P.one
  push_cast
  linarith only [Coarse.nu_cost bg]
end Stable

end
end NewtonI.Anchor

