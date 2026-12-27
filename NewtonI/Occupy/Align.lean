import NewtonI.Occupy.Crown
import NewtonI.Occupy.Motion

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


open NewtonI.Timing
open CoulombR3.Section3.Coordinates.Replay
variable {D : Full A.n} {S : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}
  (r : Room bg P μ)

variable (field : Field bg P μ S o)
    (w : key e = s(i,j)) (a : i ∈ S) (b₁ : j ∈ S)
    (m₀ : some e ≠ o) (edge : TightEdge P e)
    (f₁ : first P o) (xn : i ≠ j)


/-- The time in this condition is the positive part of the mark, before restoring
its bridge. The physical phase scale is read on the true Newton prefix. -/
structure Test (P : Trial A) (i j : Fin A.n) (K p q : ℝ) : Prop where
  positive : 0 < p
  speed : 0 < q
  above : P.N^(-(1/3:ℝ)) ≤ K*q
  time : ∃ t ∈ P.P.J, P.P.r i j t ≤ K*p ∧ q ≤ K*P.P.qAt i j t ∧ 2*(P.P.r i j t + ‖P.P.v i j t‖) ≤ K*q

lemma Test.swap (z : Test P i j K p q) : Test P j i K p q := by
  obtain ⟨a,b,c,t,d,u,v,r⟩ := z
  exact ⟨a,b,c,t,d,by rw [(opposite P i j t).1,(opposite P i j t).2.1,(opposite P i j t).2.2];exact ⟨u,v,r⟩⟩

lemma Test.label (z : Test P i j K p q) (w : key e = s(i,j)) :
    Test P e.l e.r K p q := by
  rcases ends w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact z
  exact z.swap

structure Aligned (P : Trial A) (e : Physical.Edge A.n) (W q : ℝ) : Prop where
  pos : 0 < q
  min : P.N^(-(1/3:ℝ)) ≤ W^6*q
  left : q ≤ W^8 * P.G.Q e
  right : P.G.Q e ≤ W^7 * q

namespace Room
include r
lemma pad (n : ℕ) (u : n ≤ 1000000) :
    wallet bg A.b ^ n * base μ P.N ≤ reserve μ P.N := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans r.ready.wallet_one) r.pay n)
    (Real.rpow_nonneg P.nn.le _)).trans ?_
  rw [reserve,←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn]
  apply Real.rpow_le_rpow_of_exponent_le P.one
  have h : (n:ℝ) ≤ 1000000 := by exact_mod_cast u
  linarith only [mul_le_mul_of_nonneg_left h P.L.hnu_pos.le,r.nu,P.L.hnu_pos]

lemma angles (t : TightEdge P e) (ht : s ∈ P.P.J) :
    P.G.Q e ≤ wallet bg A.b * P.P.qAt e.l e.r s ∧
    P.P.qAt e.l e.r s ≤ wallet bg A.b ^ 2 * P.G.Q e := by
  obtain ⟨x,y⟩ := isolated_scale r.ready.stop t.1 s ht
  have pu : 0 < P.P.qAt e.l e.r s := (P.G.path e).qq ht
  have z : 2/A.T * P.P.qAt e.l e.r s ≤ wallet bg A.b * P.P.qAt e.l e.r s :=
    mul_le_mul_of_nonneg_right r.length pu.le
  refine ⟨le_trans ?_ z, y.trans (mul_le_mul_of_nonneg_right ?_ (P.G.QQ e).le)⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ A.D.B.hT]
    linarith only [x]
  have a : Real.sqrt (P.G.θ e) ≤ 1 := by simpa using Real.sqrt_le_sqrt t.2.le
  rw [sq]
  exact mul_le_mul r.coeff (by linarith only [a,r.ready.large])
    (by positivity) (zero_le_one.trans r.ready.wallet_one)


/-- Even for a restored bridge the energy contribution to q is absorbed on a
light isolated edge. Only the phase before translation is used. -/
lemma kinetic (sm : P.G.w e ≤ P.N^μ) (iso : TightEdge P e) (ht : t ∈ P.P.J) :
    P.P.qAt e.l e.r t ≤ 2*(P.P.r e.l e.r t + ‖P.P.v e.l e.r t‖) := by
  let W := wallet bg A.b
  let u := P.P.r e.l e.r t
  let x := P.P.qAt e.l e.r t
  have pu : 0 < u := P.P.rr e.ne ht
  have px : 0 < x := (P.G.path e).qq ht
  have wp : 0 < W := zero_lt_one.trans_le r.ready.wallet_one
  have a : 1 ≤ P.N * base μ P.N * P.G.Q e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.G.Q_lower e)
      (mul_nonneg P.nn.le (Real.rpow_nonneg P.nn.le _)))
    rw [base, mul_assoc, ←Real.rpow_add P.nn]
    rw [show P.N * P.N ^ (-(1/2:ℝ)-μ + -(1/3:ℝ)) =
      P.N^(1+(-(1/2:ℝ)-μ + -(1/3:ℝ))) by rw [Real.rpow_add P.nn (1:ℝ),Real.rpow_one] ]
    apply Real.one_le_rpow P.one
    linarith only [r.bound]
  have z : W^3 * base μ P.N ≤ u * P.G.Q e :=
    (r.pad 3 (by decide)).trans ((r.range sm iso.1.1).trans
      (mul_le_mul_of_nonneg_right (P.G.minimal _ _ ht) (P.G.QQ _).le))
  have h₁ : W^3 ≤ P.N * u * P.G.Q e ^ 2 := by
    refine (le_mul_of_one_le_right (pow_pos wp 3).le a).trans ?_
    linarith only [mul_le_mul_of_nonneg_left z (mul_pos P.nn (P.G.QQ e)).le]
  have h₂ : W^3 ≤ P.N * u * (W*x)^2 :=
    h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.G.QQ e).le (r.angles iso ht).1 2)
      (mul_pos P.nn pu).le)
  have h₃ : 4 ≤ P.N * u * x^2 := by
    apply (mul_le_mul_iff_right₀ (pow_pos wp 2)).mp
    have h : 4 ≤ W := by change 4 ≤ wallet bg A.b; linarith only [r.ready.large]
    linarith only [mul_le_mul_of_nonneg_left h (pow_pos wp 2).le,h₂]
  have k : Real.sqrt ((P.N*u)⁻¹) ≤ x/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [inv_le_iff_one_le_mul₀ (mul_pos P.nn pu)]
    linarith only [h₃]
  have h : x ≤ u + ‖P.P.v e.l e.r t‖ + Real.sqrt ((P.N*u)⁻¹) := min_le_right ..
  change x ≤ 2*(u + _)
  linarith only [h,k]

lemma aligned (k : K ≤ wallet bg A.b ^ 6) (sm : P.G.w e ≤ P.N^μ)
    (iso : TightEdge P e) (d : Test P e.l e.r K p q) :
    Aligned P e (wallet bg A.b) q ∧ base μ P.N ≤ p*q := by
  let W := wallet bg A.b
  have wp : 0 < W := zero_lt_one.trans_le r.ready.wallet_one
  obtain ⟨t,ht,r₁,r₂,r₃⟩ := d.time
  obtain ⟨u,v⟩ := r.angles iso ht
  replace r₃ := (r.kinetic sm iso ht).trans r₃
  have q₀ : 0 < P.P.qAt e.l e.r t := (P.G.path e).qq ht
  have h : P.G.Q e ≤ W^7*q := by
    rw [pow_succ',mul_assoc]
    exact u.trans (mul_le_mul_of_nonneg_left (r₃.trans
      (mul_le_mul_of_nonneg_right k d.speed.le)) wp.le)
  refine ⟨⟨d.speed,d.above.trans (mul_le_mul_of_nonneg_right k d.speed.le),?_,h⟩,?_⟩
  · change q ≤ W^(6+2)*P.G.Q e
    rw [pow_add,mul_assoc]
    exact r₂.trans (mul_le_mul k v q₀.le (pow_pos wp 6).le)
  have d₁ : P.G.p e ≤ W^6 * p := (P.G.minimal e t ht).trans
    (r₁.trans (mul_le_mul_of_nonneg_right k d.positive.le))
  apply (mul_le_mul_iff_right₀ (pow_pos wp 13)).mp
  refine (r.pad 13 (by decide)).trans ((r.range sm iso.1.1).trans
    ((mul_le_mul d₁ h (P.G.QQ _).le (mul_nonneg (pow_pos wp _).le d.positive.le)).trans_eq ?_))
  rw [mul_mul_mul_comm,←pow_add]

end Room


end
end NewtonI.TwoChords.Residence



