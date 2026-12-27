import NewtonI.Anchor.Wallet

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
open NewtonI.Coordinates NewtonI.Seed
open scoped Sym2
variable {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {J : Full A.n} {n : ℕ}
structure Stable (bg : Background) (P : Trial A) : Prop where
  one : 1 < P.N
  stop : P.Stopped
  narrow : NewtonI.Spread.Narrow P bg
  pay : wallet bg A.b ≤ P.N^nu bg
  tube : A.b^A.p ≤ wallet bg A.b
  beta : P.F ≤ P.N^mu₁
  coeff : P.L.nu = nu bg
  funds : Funds A.D.B P.N (Predict.depth P) (Predict.slack bg A)
  work : Real.exp (1+2*A.D.B.L0) ≤ A.b

lemma stable (bg : Background) (h : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err h → P.Stopped → Stable bg P := by
  have t := (tendsto_rpow_atTop (kappa_pos bg h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [NewtonI.Spread.narrow_eventual bg h,Predict.prepared bg h,
    t.eventually_ge_atTop bg.L0,t.eventually_ge_atTop (Real.exp (4*bg.L0)),
    t.eventually_ge_atTop (Real.exp (1+2*bg.L0))]
    with n g p v e w A m P q s
  have j := p m P q
  have e₁ : (n:ℝ)^kappa bg err = A.b := by rw [P.scale,q,m.1];rfl
  have e₂ : A.b ≤ Predict.slack bg A := le_self_pow₀ A.b1 (by unfold centrePow;omega)
  have e₃ : A.D.B.L0 = bg.L0 := m.2.2.2.2.2.2
  refine ⟨lt_of_lt_of_le (by norm_num : (1:ℝ) < 3) (by exact_mod_cast P.thre),s,g m P q,wallet_paid q,wallet_tube m,?_,by rw [Trial.L,q];rfl,
    ⟨j.toBudget,?_,?_⟩,?_⟩
  · change P.N^P.q.β ≤ _
    apply Real.rpow_le_rpow_of_exponent_le P.one
    rw [q]
    change gamma bg err / 2 ≤ _
    have l := (time_gaps bg h).2.2.2.1
    unfold seedEta at l
    linarith only [l,Speed.tau_nu bg,nu_gap bg,nu_pos bg]
  · rw [e₃];exact (v.trans e₁.le).trans e₂
  · rw [e₃];exact (e.trans e₁.le).trans e₂
  rw [e₃];exact w.trans e₁.le

namespace Stable
variable (a : Stable bg P)
include a
lemma large : 10^12 ≤ wallet bg A.b := a.funds.big.trans (wallet_slack ..)
lemma wide : 8 ≤ P.N^nu bg := by linarith only [a.large,a.pay]
lemma primary_room : reserve P.N ≤ primary P.N :=
  Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [mu_gap.1])
lemma room :
    4 * (2*P.N^(-(1/2:ℝ)+(seedTau bg+mu₁/2))) ≤ reserve P.N := by
  rw [←mul_assoc,show (4:ℝ)*2=8 by norm_num]
  refine le_trans (mul_le_mul_of_nonneg_right a.wide (Real.rpow_nonneg P.nn.le _)) ?_
  rw [←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith only [Speed.tau_nu bg,nu_gap bg,nu_pos bg])

lemma loss : 2 * Prefix.loss A.n A.b P.M P.q.K (P.N^mu₁) ≤ reserve P.N := by
  have h : 1 ≤ (P.q.K:ℝ) := by
    have g : 0 < P.q.K := Nat.ceil_pos.mpr (div_pos (by norm_num) P.q.bp)
    exact_mod_cast g
  have m : 0 ≤ P.M := (norm_nonneg _).trans ((P.mask a.stop).smooth ⟨0,P.P.size⟩ 0 P.P.zero)
  have u := Prefix.charge_nn A (P.N^mu₁)
  refine le_trans ?_ a.room
  unfold Prefix.loss
  have x : P.M + (P.q.K:ℝ)*Prefix.charge A.n A.b (P.N^mu₁) ≤
      2*P.N^(-(1/2:ℝ)+(seedTau bg+mu₁/2)) := a.narrow.row mu_gap.1.le
  linarith only [m,x,mul_le_mul_of_nonneg_right h u]
end Stable

end
end NewtonI.Anchor


