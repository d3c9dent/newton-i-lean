import NewtonI.Predict.Centre
import NewtonI.Tree.Paper
import NewtonI.Pins.Scales

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

open Physical Physical.Trial Physical.Prefix Weights
open scoped Interval
open CoulombR3.Section3.TreeVolume (pre)
variable {A : Cover.Family} {P Q : Trial A} {e : Edge A.n} {bg : Background} {err : ℝ}
  {he : 0 < err} {z : RoughPin}

abbrev slack (bg : Background) (A : Cover.Family) := A.b ^ centrePow bg
abbrev width (N : ℝ) := N ^ (-(1:ℝ)/4)
abbrev depth (P : Trial A) := P.N^P.q.df

structure Budget (N D W : ℝ) : Prop where
  one : 1 ≤ N
  big : 10^12 ≤ W
  low : 144 ≤ D
  small : D ≤ W
  pay : W^100 ≤ N^((1:ℝ)/1000)
  loss : Real.exp (4+221184128*(1+Real.log D)) ≤ W^2

lemma exp_price (hn : 1 ≤ N) (he : 0 < err)
    (hh : Real.exp 221184132 ≤ N^kappa bg err)
    (hb : N^kappa bg err ≤ W) :
    Real.exp (4+221184128*(1+Real.log (N^df bg err))) ≤ W^2 := by
  have hN := zero_lt_one.trans_le hn
  have hd : 221184128 * df bg err ≤ kappa bg err := by
    have hk := kappa_pos bg he
    norm_num [df,Cf,Fpow,Focus.power,Focus.logCost,stepK]
    linarith
  rw [show 4+221184128*(1+Real.log (N^df bg err)) =
    221184132 + Real.log N * (221184128 * df bg err) by rw [Real.log_rpow hN];ring,
    Real.exp_add,←Real.rpow_def_of_pos hN,sq]
  exact mul_le_mul (hh.trans hb) ((Real.rpow_le_rpow_of_exponent_le hn hd).trans hb)
    (by positivity) ((Real.exp_pos _).le.trans (hh.trans hb))

structure Prepared (P : Trial A) (bg : Background) : Prop extends
    Budget P.N (depth P) (slack bg A) where
  matchC : profilePower A = bg.p
  tide : A.H ≤ slack bg A
  mass : A.M ≤ slack bg A
  duration : A.T = bg.T
  span : bg.T⁻¹ ≤ slack bg A

lemma prepared (bg : Background) (he : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err he → Prepared P bg := by
  have b := (tendsto_rpow_atTop (kappa_pos bg he)).comp tendsto_natCast_atTop_atTop
  have d := (tendsto_rpow_atTop (df_pos bg he)).comp tendsto_natCast_atTop_atTop
  filter_upwards [b.eventually (eventually_ge_atTop (Real.exp 221184132)),
    b.eventually (eventually_ge_atTop (10^12)), b.eventually (eventually_ge_atTop bg.H),
    b.eventually (eventually_ge_atTop bg.M), d.eventually (eventually_ge_atTop 144),
    b.eventually (eventually_ge_atTop bg.T⁻¹)]
    with n h₁ h₂ h₃ h₄ h₅ h₆ A h P g
  have ee : (n:ℝ) = P.N := congrArg Nat.cast h.1.symm
  have eq : (n:ℝ)^kappa bg err = A.b := by rw [ee,P.scale,g];rfl
  have eb : (n:ℝ)^kappa bg err ≤ slack bg A := by
    rw [eq]; exact le_self_pow₀ A.b1 (by unfold centrePow; omega)
  have ed : (n:ℝ)^df bg err = depth P := by rw [ee,depth,g];rfl
  have hn : 1 ≤ (n:ℝ) := P.one.trans ee.ge
  refine ⟨⟨P.one,le_trans h₂ eb,le_trans h₅ ed.le,ed.ge.trans
      ((Real.rpow_le_rpow_of_exponent_le hn (df_le_kappa bg he)).trans eb),?_,?_⟩,
    matches_profile h,h.2.2.1.le.trans (le_trans h₃ eb),
    h.2.2.2.1.le.trans (le_trans h₄ eb),h.2.1,le_trans h₆ eb⟩
  · rw [slack,←eq,←ee,←Real.rpow_mul_natCast (Nat.cast_nonneg n),
      ←Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    apply Real.rpow_le_rpow_of_exponent_le hn
    have hc := d2_le_chi_div_200 bg
    unfold chiMin at hc
    push_cast
    linarith only [hc,Tree.nu_short bg,(pin_kappa_small bg he).2]
  · rw [←ed]
    exact exp_price hn he h₁ eb

end
end NewtonI.Predict


