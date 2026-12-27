import NewtonI.Anchor.Tiny
import NewtonI.Spread.Paper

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
variable {N M R T S s t u v a a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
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
open NewtonI.Coordinates NewtonI.Seed
open scoped Sym2
variable {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {J : Full A.n} {n : ℕ}
def mu₀ : ℝ := 10 ^ (-6:ℤ)
def iota : ℝ := 10 ^ (-8:ℤ)
def primary (N : ℝ) := N^(-(1:ℝ)/2 + 2*mu₁)
def secondary (N : ℝ) := N^(-(1:ℝ)/2 + 4*mu₁)
def reserve (N : ℝ) := N^(-(1:ℝ)/2 + mu₁)
def amount (bg : Background) := centrePow bg + bg.pTube + 100
def wallet (bg : Background) (b : ℝ) := b^amount bg
def bonus (bg : Background) (N : ℝ) := N^(3*nu bg)
lemma mu_gap : 0 < mu₁ ∧ mu₁ < mu₀ ∧ mu₀ < 1/1000 := by norm_num [mu₁,mu₀]

lemma nu_gap (bg : Background) : 10^9 * nu bg < mu₁ := by
  have a := (Seed.star_gap bg).trans_le (min_le_left _ _)
  have o : 1 ≤ ((Gcut bg:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have l := (le_mul_of_one_le_left (show 0 ≤ max (zeta bg) (lamStar bg) from
    (zeta_pos bg).le.trans (le_max_left ..)) o)
  have b : 10^6 * lamStar bg < mu₁ := by
    linarith only [a,l,le_max_right (zeta bg) (lamStar bg)]
  unfold nu
  unfold lamStar at b
  linarith only [b,lam_pos bg]

lemma amount_le (bg : Background) :
    (amount bg : ℝ) * 10 ≤ ledgerPower bg := by
  unfold amount ledgerPower centrePow Settings.power
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) bg.pTube,Nat.cast_nonneg (α:=ℝ) bg.p]

lemma scaled_price (bg : Background) (h : 0 < err) :
    kappa bg err * (amount bg : ℝ) * (1000000*((seedLimit bg:ℝ)+1)) ≤ seedTau bg := by
  have j : 1 ≤ (seedLimit bg:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have z : (amount bg:ℝ)*((seedLimit bg:ℝ)+1) ≤ seedPower bg := by
    refine mul_le_mul (show (amount bg:ℝ) ≤ ledgerPower bg by
      linarith only [amount_le bg,Nat.cast_nonneg (α:=ℝ) (amount bg)]) ?_
      (zero_le_one.trans j) (ledgerPower_pos bg).le
    exact (le_self_pow₀ j (by decide : (2:ℕ) ≠ 0)).trans (le_mul_of_one_le_right
      (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))))
  have e := eps_seed bg h
  unfold seedEta at e
  linarith only [mul_le_mul_of_nonneg_left z (kappa_pos bg h).le,seed_budget bg h,e]

lemma wallet_paid (h : P.q = qChoice bg err h₀) :
    wallet bg A.b ≤ P.N ^ nu bg := by
  rw [wallet,P.scale,h]
  change (P.N ^ kappa bg err) ^ amount bg ≤ _
  rw [← Real.rpow_mul_natCast P.nn.le]
  apply Real.rpow_le_rpow_of_exponent_le P.one
  refine le_trans ?_ (Speed.tau_nu bg)
  exact (le_mul_of_one_le_right (mul_nonneg (kappa_pos bg h₀).le (Nat.cast_nonneg (amount bg)))
    (by linarith only [Nat.cast_nonneg (α:=ℝ) (seedLimit bg)] :
      (1:ℝ) ≤ 1000000*((seedLimit bg:ℝ)+1))).trans (scaled_price bg h₀)

lemma wallet_slack (bg : Background) (A : Cover.Family) : Predict.slack bg A ≤ wallet bg A.b :=
  pow_le_pow_right₀ A.b1 (by unfold amount;omega)
lemma wallet_tube (a : Matches bg A n) : A.b^A.p ≤ wallet bg A.b := by
  rw [matches_tube a];exact pow_le_pow_right₀ A.b1 (by unfold amount;omega)

lemma wallet_mono (bg : Background) {b : ℝ} (l : 1 ≤ b) : b ≤ wallet bg b :=
  le_self_pow₀ l (by unfold amount;omega)

end
end NewtonI.Anchor
