import NewtonI.Occupy.Paper
import NewtonI.Anchor.Centers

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
    {s t t' p q Q H W b d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3} {bg : Physical.Background} {err : ℝ} {h₀ : 0 < err}

open NewtonI.Anchor (wallet mu₀ mu_gap nu_gap iota)
open NewtonI.Seed (mu₁)
open CoulombR3.Section3.TwoChords.Residence (base thick thin reserve reward trace_reward)
variable (m : Physical.Matches bg A A.n) (st : P.Stopped) (tr : P.traceSize) (li : P.light)
   (small : P.G.w e ≤ P.N^μ)
   (ha : P.passing e) (sh : P.G.θ e ≤ 1)
open scoped Sym2


open NewtonI.Timing
open CoulombR3.Section3.Coordinates.Replay
variable {D : Full A.n} {S : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}
  (r : Room bg P μ)

variable (field : Field bg P μ S o)
    (w : key e = s(i,j)) (a : i ∈ S) (b₁ : j ∈ S)
    (m₀ : some e ≠ o) (edge : TightEdge P e)
    (f₁ : first P o) (xn : i ≠ j)

variable [Short B] (x₀ : Admit B P μ i X) (y₀ : Admit B P μ j Y)
    (c : wallet bg A.b^16 ≤ C) (ck : K ≤ wallet bg A.b^6)
    (s₀ : s ≤ P.P.s)
include r in
lemma Room.trace_min (sm : P.G.w e ≤ P.N^μ) (ht : t ∈ P.P.J) :
    base μ P.N ≤ P.P.r e.l e.r t := by
  have p := P.P.rr e.ne ht
  have z : 0 < P.P.r e.l e.r t := p
  have h := pow_le_pow_left₀ (inv_pos.mpr z).le
    (P.inv_le_spikeU (e:=e) r.ready.stop r.trace ht) 2
  rw [P.spikeU_sq] at h
  refine (le_mul_of_one_le_left (Real.rpow_nonneg P.nn.le _)
    (one_le_pow₀ r.ready.wallet_one (n:=1))).trans
      ((r.pad 1 (by decide)).trans (trace_reward P.nn z (h.trans ?_)))
  have v : (P.G.path e).Z ≤ P.N^P.L.nu :=
    (P.zLog e).trans (P.sizes r.ready.stop).log
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ A.bp.le P.b_nu 204) P.nn.le) v
      (P.G.path e).ZZ.le (mul_nonneg (pow_nonneg (Real.rpow_nonneg P.nn.le _) _) P.nn.le))
    sm (P.G.ww e).le (by positivity [P.nn])).trans ?_
  rw [mul_comm (_^ (204:ℕ)) P.N,mul_assoc,mul_assoc,←Real.rpow_mul_natCast P.nn.le,
    ←Real.rpow_add P.nn,←Real.rpow_add P.nn]
  apply mul_le_mul_of_nonneg_left _ P.nn.le
  apply Real.rpow_le_rpow_of_exponent_le P.one
  push_cast
  linarith only [r.nu,P.L.hnu_pos]

include r in
lemma Room.tight_anchor (mode : Bool) :
    Anchor.price bg A.b P.N mode ≤ thick μ P.N := by
  have v : Anchor.extra bg P.N mode ≤ Anchor.bonus bg P.N := by
    unfold Anchor.extra;split;exact le_rfl;exact r.ready.bonus_one
  have g := mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (zero_le_one.trans r.ready.wallet_one) r.ready.pay 20)
    v (zero_le_one.trans (r.ready.extra_ge mode)) (pow_nonneg (Real.rpow_nonneg P.nn.le _) _))
    (show 0 ≤ Anchor.primary P.N from Real.rpow_nonneg P.nn.le _)
  refine g.trans ?_
  unfold Anchor.bonus Anchor.primary thick
  rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn,←Real.rpow_add P.nn]
  apply Real.rpow_le_rpow_of_exponent_le P.one
  push_cast
  linarith only [nu_gap bg,r.bounds.1,nu_pos bg]


end
end NewtonI.TwoChords.Residence
