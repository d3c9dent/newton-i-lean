import NewtonI.Occupy.Actual
import NewtonI.Interval.Pass
import CoulombR3.Section3.ResidenceBase

open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords.Residence
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Weights
open NewtonI.Coarse (phaseAt)
open NewtonI.Spread (Short shortTime)
open CoulombR3.Section3.TwoChords.Residence (geometric negative_time)

set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 4500

variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
    {A : Cover.Family} {P : Trial A} {e f g : Physical.Edge A.n} {i j z : Fin A.n}
    {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {s t t' p q Q H W a b d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3} {bg : Physical.Background} {err : ℝ} {h₀ : 0 < err}

open NewtonI.Anchor (wallet mu₀ mu_gap nu_gap iota)
open NewtonI.Seed (mu₁)
open CoulombR3.Section3.TwoChords.Residence (base thick thin reserve reward trace_reward)
variable (m : Physical.Matches bg A A.n) (st : P.Stopped) (tr : P.traceSize) (li : P.light)
   (small : P.G.w e ≤ P.N^μ)
   (ha : P.passing e) (sh : P.G.θ e ≤ 1)
open scoped Sym2

def TightEdge (P : Trial A) (e : Physical.Edge A.n) := P.passing e ∧ P.G.θ e < 1

structure Room (bg : Background) (P : Trial A) (μ : ℝ) : Prop where
  ready : Anchor.Ready bg P
  trace : P.traceSize
  light : P.light
  bounds : mu₁ ≤ μ ∧ μ ≤ mu₀
  length : 2 / A.T ≤ wallet bg A.b
  coeff : const A ≤ wallet bg A.b
  dist : P.Cdist ≤ wallet bg A.b

variable (r : Room bg P μ)

namespace Room
include r

lemma pay : wallet bg A.b ≤ P.N^P.L.nu := by rw [r.ready.coeff];exact r.ready.pay
lemma scale : 8 ≤ P.N^P.L.nu := by rw [r.ready.coeff];exact r.ready.wide
lemma nu : 10^9*P.L.nu < μ := by rw [r.ready.coeff];exact (nu_gap bg).trans_le r.bounds.1
lemma bound : μ ≤ 1/1000 := r.bounds.2.trans mu_gap.2.2.le
lemma rho : P.L.rho ≤ μ := by
  have a := P.L.hlam_lt
  have b := r.bounds.1
  norm_num [mu₁,LocalTestParams.rho,LocalTestParams.sigma] at a b ⊢
  linarith only [a,b]
lemma pos : 0 < μ := mu_gap.1.trans_le r.bounds.1

lemma calm (s : P.G.w e ≤ P.N^μ) : ¬P.P.tiny e := by
  intro a
  exact (Real.rpow_lt_rpow_of_exponent_lt r.ready.one
    (show μ < 1/3-5*P.L.nu by linarith only [r.nu,r.bound])).not_ge
      ((P.binary_start a).trans s)

lemma start_floor (s : P.G.w e ≤ P.N^μ) :
    reserve μ P.N ≤ P.P.r e.l e.r 0 * P.G.Q e := by
  let U := P.G.path e
  have z : U.Z ≤ P.N^(μ/2) := ((P.zLog e).trans (P.sizes r.ready.stop).log).trans
    (Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [r.nu,P.L.hnu_pos]))
  have h : U.start ≤ P.N^(μ/2 + μ) := by
    rw [Real.rpow_add P.nn]
    exact (div_le_iff₀' U.ZZ).mp (P.G.extra e).start_le |>.trans
      (mul_le_mul z s (P.G.ww _).le (Real.rpow_nonneg P.nn.le _))
  apply reward P.nn (P.P.rr e.ne P.P.zero) (P.G.QQ _)
  rw [mul_assoc, mul_inv,← div_eq_mul_inv]
  exact h

lemma thick_speed (s : P.G.w e ≤ P.N^μ) :
    base μ P.N ≤ P.G.Q e ^ 2 := by
  have b : 2 * A.M ≤ P.N^(P.L.nu+P.L.nu) := by
    rw [Real.rpow_add P.nn]
    exact mul_le_mul (by linarith only [r.scale])
      ((P.mass_le_Cvel.trans (P.vel_b r.trace)).trans P.b_nu)
      (by linarith only [A.mass]) (Real.rpow_nonneg P.nn.le _)
  have h : P.P.r e.l e.r 0 ≤ P.N^(P.L.nu+P.L.nu)*P.G.Q e := by
    rcases lt_or_ge (P.G.Q e) 1 with h|h
    · exact (P.slow_q e h).trans (le_mul_of_one_le_left (P.G.QQ _).le
        (Real.one_le_rpow P.one (by linarith only [P.L.hnu_pos])))
    exact ((P.P.bounds P.init _ _).1.trans b).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg P.nn.le _) h)
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos P.nn (P.L.nu+P.L.nu))).mp
  rw [sq,←mul_assoc]
  refine le_trans ?_ ((r.start_floor s).trans (mul_le_mul_of_nonneg_right h (P.G.QQ _).le))
  rw [base,reserve,←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [r.nu,P.L.hnu_pos])

lemma shallow (s : P.G.w e ≤ P.N^μ) (iso : P.G.isolated P.L e) : P.G.θ e < 1 := by
  by_contra! g
  have h := Near.height_floor r.ready.stop iso (P.sizes r.ready.stop).small
    (show P.N^(-(0:ℝ)) ≤ P.G.θ e by simpa using g)
  have a := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg P.nn.le _)
    (P.G.Q_lower e) 2) (Real.rpow_nonneg P.nn.le _)).trans (h.trans s)
  rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn] at a
  refine (Real.rpow_lt_rpow_of_exponent_lt r.ready.one ?_).not_ge a
  unfold LocalTestParams.chi
  push_cast
  linarith only [r.nu,r.bound,P.L.hnu_pos]

lemma range (s : P.G.w e ≤ P.N^μ) (iso : P.G.isolated P.L e) :
    reserve μ P.N ≤ P.G.p e * P.G.Q e := by
  apply reward P.nn (P.G.pp e) (P.G.QQ _)
  have d := P.sizes r.ready.stop
  refine (d.profiles e iso).base.trans (mul_le_mul
    (d.small.trans (Real.rpow_le_rpow_of_exponent_le P.one (show P.L.chi ≤ μ/2 by
      unfold LocalTestParams.chi; linarith only [r.nu,P.L.hnu_pos]))) s
    (P.G.ww e).le (Real.rpow_nonneg P.nn.le _) |>.trans_eq (Real.rpow_add P.nn ..).symm)

end Room

end
end NewtonI.TwoChords.Residence
