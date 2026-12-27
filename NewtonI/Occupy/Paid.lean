import NewtonI.Occupy.Strong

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
def paysFast (C μ N Q p q : ℝ) := base μ N ≤ p*q ∧ Q ≤ C*q

include field c ck in
lemma quick (x : i ∈ S) (a : j ∈ S) (w : key e = s(i,j)) (m : some e ≠ o)
    (t : Test P i j K p q) (v : o = some g) (uq : Q ≤ 2*P.G.Q g) (l : Fast P e g) :
    paysFast C μ P.N Q p q := by
  have fo := touch w x a
  have z := field.isolate fo m (fun g' e' _ => Or.inr
    (by rw [←Option.some.inj (v.symm.trans e')];exact l))
  obtain ⟨r₁,pay⟩ := field.room.aligned ck (field.edge e (.inl fo.1) m) z (t.label w)
  have lg := field.room.ready.large
  have u := field.room.ready.wallet_one
  have w₀ := mul_le_mul_of_nonneg_right (show 16 ≤ wallet bg A.b by linarith only [lg])
    (pow_nonneg (zero_le_one.trans u) 7)
  rw [←pow_succ'] at w₀
  have w₁ := w₀.trans ((pow_le_pow_right₀ u (by decide : 7+1 ≤ 16)).trans c)
  have w₂ := mul_le_mul_of_nonneg_right w₁ t.speed.le
  unfold Fast at l
  exact ⟨pay,by linarith only [uq,l,r₁.right,w₂]⟩

include field ck in
lemma paid (x : i ∈ S) (a : j ∈ S) (w : key e = s(i,j)) (m : some e ≠ o)
    (t : Test P i j K p q) (l : TightEdge P e) : base μ P.N ≤ p*q :=
  (field.room.aligned ck (field.edge e (.inl (touch w x a).1) m) l (t.label w)).2

include r in
lemma hinge_grid (lo : P.G.Q e ≤ Q) (hi : Q ≤ 2*P.G.Q e) :
    Aligned P e (wallet bg A.b) Q := by
  have u := r.ready.wallet_one
  have pq := (P.G.QQ _).trans_le lo
  refine ⟨pq,((P.G.Q_lower _).trans lo).trans (le_mul_of_one_le_left pq.le (one_le_pow₀ u)),?_,
    lo.trans (le_mul_of_one_le_left pq.le (one_le_pow₀ u))⟩
  exact hi.trans (mul_le_mul_of_nonneg_right ((show 2 ≤ wallet bg A.b by
    linarith only [r.ready.large]).trans (le_self_pow₀ u (by decide))) (P.G.QQ _).le)

structure PairKernel (B : Coarse.Kit) (P : Trial A) (K μ C : ℝ)
    (S : Set (Fin A.n)) (o : Option (Physical.Edge A.n)) : Prop where
  all : ∀ {i j} {X Y : ℝ → PhasePoint}, i ∈ S → j ∈ S → i ≠ j →
    Admit B P μ i X → Admit B P μ j Y → ∀ s ≤ P.P.s,
    Speed B P X Y C 1 ∧ Tight B X Y s (thick μ P.N) (thin μ P.N) (C*P.N^(1/3:ℝ))
  direct : ∀ {i j : Fin A.n} {X Y : ℝ → PhasePoint} {e : Physical.Edge A.n} {p q : ℝ},
    i ∈ S → j ∈ S → key e = s(i,j) → some e ≠ o →
    (first P o ∨ ∀ g, o = some g → ¬ e.Adj g ∨ Fast P e g) →
    Test P i j K p q → Admit B P μ i X → Admit B P μ j Y → ∀ s ≤ P.P.s,
    base μ P.N ≤ p*q ∧ Strong B P μ C X Y s q
  fixed : ∀ {i j : Fin A.n} {X Y : ℝ → PhasePoint} {g : Physical.Edge A.n} {Q : ℝ},
    o = some g → key g = s(i,j) → 0 < Q → P.G.Q g ≤ Q → Q ≤ 2*P.G.Q g →
    Admit B P μ i X → Admit B P μ j Y → ∀ s ≤ P.P.s, Strong B P μ C X Y s Q
  crown : ∀ {i j z} {e f g : Physical.Edge A.n} {p q u v Q : ℝ}, i ∈ S → j ∈ S → z ∈ S →
    key e = s(i,j) → some e ≠ o → Test P i j K p q →
    key f = s(j,z) → some f ≠ o → Test P j z K u v →
    o = some g → key g = s(i,z) → Q ≤ 2*P.G.Q g →
    paysFast C μ P.N Q p q ∨ paysFast C μ P.N Q u v
  adjacent : ∀ {i j z} {e f : Physical.Edge A.n} {p q u v : ℝ}, i ∈ S → j ∈ S → z ∈ S →
    key e = s(i,j) → some e ≠ o → Test P i j K p q →
    key f = s(i,z) → some f ≠ o → Test P i z K u v → j ≠ z →
    (∀ g, o = some g → i ≠ g.l ∧ i ≠ g.r) →
    base μ P.N ≤ p*q ∨ base μ P.N ≤ u*v

end
end NewtonI.TwoChords.Residence

