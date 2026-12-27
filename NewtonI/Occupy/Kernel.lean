import NewtonI.Occupy.Align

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


structure Admit (B : Coarse.Kit) (P : Trial A) (μ : ℝ)
    (i : Fin A.n) (X : ℝ → PhasePoint) : Prop where
  motion : Moves B X
  close : near B P i X (thick μ P.N)

def Tight (B : Coarse.Kit) (X Y : ℝ → PhasePoint) (s E b D₀ : ℝ) :=
  ∀ δ, 0 < δ → E ≤ δ → peak (untilTime B s) b δ X Y ≤ ENNReal.ofReal (D₀/b)

def Speed (B : Coarse.Kit) (P : Trial A) (X Y : ℝ → PhasePoint) (C q : ℝ) :=
  ∀ u ∈ Icc (-B.Tbar) P.P.s, ‖(X u).2-(Y u).2‖ ≤ C*q

lemma Speed.past (v : Speed B P X Y C q) (cx : Moves B X) (cy : Moves B Y)
    (s₁ : s ∈ B.interval) (s₀ : s ≤ P.P.s) : past B C q X Y s :=
  cx.past_of cy s₁ fun t ht => v t ⟨ht.1.1,(mem_Iic.mp ht.2).trans s₀⟩

def Strong (B : Coarse.Kit) (P : Trial A) (μ C : ℝ)
    (X Y : ℝ → PhasePoint) (s q : ℝ) :=
  Speed B P X Y C q ∧ Tight B X Y s (thick μ P.N) (thin μ P.N) (C/q)


variable [Short B] (x₀ : Admit B P μ i X) (y₀ : Admit B P μ j Y)
    (c : wallet bg A.b^16 ≤ C) (ck : K ≤ wallet bg A.b^6)
    (s₀ : s ≤ P.P.s)

include r x₀ y₀ w s₀ in
lemma kernel_cost (nb : ¬P.P.tiny e) (pq : 0 < q)
    (minq : ∀ t ∈ P.P.J, q ≤ P.P.qAt e.l e.r t) (pc : factor P.Cdist ≤ C*q) :
    Tight B X Y s (thick μ P.N) (thin μ P.N) C := by
  intro δ hd ed
  have hb : 0 < thin μ P.N := Real.rpow_pos_of_pos P.nn _
  have f : factor P.Cdist / (thin μ P.N * q) ≤ C / thin μ P.N := by
    rw [div_le_div_iff₀ (by positivity) hb,mul_comm (thin μ P.N),←mul_assoc]
    exact mul_le_mul_of_nonneg_right pc hb.le
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal f)
  rcases ends w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact witness r.ready.stop r.light nb pq minq (genuine nb) x₀.motion.cont y₀.motion.cont
      x₀.close y₀.close s₀ hb hd ed
  rw [peak,BTest_comm]
  exact witness r.ready.stop r.light nb pq minq (genuine nb) y₀.motion.cont x₀.motion.cont
    y₀.close x₀.close s₀ hb hd ed

namespace Room
include r
lemma factor_le : factor P.Cdist ≤ wallet bg A.b ^ 2 := by
  have a := r.ready.large
  unfold factor
  linarith only [r.dist,a,mul_le_mul_of_nonneg_right (show 1000 ≤ wallet bg A.b by
    linarith only [a]) (zero_le_one.trans r.ready.wallet_one)]
lemma small_error : thick μ P.N ≤ P.N^(-(1/3:ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [r.bound])
lemma scale_pays (x : ℝ) (xp : 0 ≤ x) :
    2*(wallet bg A.b)^8*x + 2*((wallet bg A.b)^6*x) ≤ wallet bg A.b ^ 16 * x := by
  rw [show 2*(wallet bg A.b)^8*x + 2*((wallet bg A.b)^6*x) =
    (2*wallet bg A.b^8+2*wallet bg A.b^6)*x by ring]
  have l := r.ready.wallet_one
  apply mul_le_mul_of_nonneg_right _ xp
  have h := pow_le_pow_right₀ l (show 6 ≤ 8 by decide)
  have u := mul_le_mul_of_nonneg_right (show 4 ≤ wallet bg A.b by linarith only [r.ready.large])
    (pow_nonneg (zero_le_one.trans l) 8)
  rw [←pow_succ'] at u
  have a := u.trans (pow_le_pow_right₀ l (show 9 ≤ 16 by decide))
  linarith only [h,a]
end Room

include x₀ y₀ in
lemma near_bound (ht : t ∈ Icc (-B.Tbar) P.P.s) :
    ‖(X t).2-(Y t).2‖ ≤ ‖P.P.v i j (max t 0)‖ + 2*thick μ P.N :=
  (x₀.close.pair y₀.close ht).2

end
end NewtonI.TwoChords.Residence

