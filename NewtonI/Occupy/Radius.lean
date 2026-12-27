import NewtonI.Occupy.Room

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

def FirstRange (P : Trial A) (g : Physical.Edge A.n) := P.G.w g ≤ P.N^(1/2-iota)
def Fast (P : Trial A) (e g : Physical.Edge A.n) := P.G.Q g ≤ 8*P.G.Q e
def first (P : Trial A) (o : Option (Physical.Edge A.n)) :=
  ∀ g, o = some g → FirstRange P g

structure Hinge (P : Trial A) (g : Physical.Edge A.n) : Prop where
  pair : P.passing g
  mild : P.G.θ g ≤ P.N^(-2*iota)

lemma Hinge.shallow (z : Hinge P g) : P.G.θ g < 1 :=
  z.mild.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg P.G.N_one (by norm_num [iota]))

structure Field (bg : Background) (P : Trial A) (μ : ℝ) (S : Set (Fin A.n))
    (o : Option (Physical.Edge A.n)) : Prop where
  room : Room bg P μ
  edge : ∀ f : Physical.Edge A.n, (f.l ∈ S ∨ f.r ∈ S) → some f ≠ o → P.G.w f ≤ P.N^μ
  apex : ∀ g, o = some g → μ = mu₁ ∧ Hinge P g

include r in
lemma boundary (stop : Seed.Halt P bg D)
    (w : ∀ e : Physical.Edge A.n, key e ∈ D.edgeSet → some e ≠ o → P.G.w e ≤ P.N^μ)
    (big : ∀ g, o = some g → μ = mu₁ ∧ Hinge P g) :
    Field bg P μ D.verts o := by
  refine ⟨r,?_,big⟩
  intro f b q
  by_cases m : key f ∈ D.edgeSet
  · exact w _ m q
  rw [←Near.price_key]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le P.one ((Anchor.eta bg).trans r.bounds.1))
  by_contra! k
  unfold key at k m
  rcases b with h|h
  · exact stop _ (.inl ⟨f.l,h,f.r,f.ne,m,k,rfl⟩)
  rw [Sym2.eq_swap] at k m
  exact stop _ (.inl ⟨f.r,h,f.l,f.ne.symm,m,k,rfl⟩)

lemma by_initial_shell (v : ∀ f, e.Adj f → P.G.w f ≤ P.N^(1-P.L.rho)*P.G.Q e^2) :
    P.G.isolated P.L e := by
  let U := P.G.path e
  obtain ⟨j,_,lo,hi⟩ := U.exists_bin (U.scale_lower 0 U.zero) (U.scale_upper 0 U.zero)
  have mass : 0 < P.G.wQ e j :=
    (div_pos U.initial U.ZZ).trans_le ((P.G.extra e).initial_shell lo hi)
  exact ⟨j,mass,fun f h => (v f (P.adj.mp h)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.G.QQ e).le hi 2) (Real.rpow_nonneg P.nn.le _))⟩

namespace Room
include r
lemma beginning (s : P.G.w e ≤ P.N^μ) :
    P.N^(1/2-2*μ) ≤ P.N^(1-P.L.rho)*P.G.Q e^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (r.thick_speed s)
    (Real.rpow_nonneg P.nn.le _))
  rw [base,←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [r.rho])

lemma fast (eq : μ = mu₁) (h : Hinge P g) (v : Fast P e g) :
    P.G.w g ≤ P.N^(1-P.L.rho)*P.G.Q e^2 := by
  have p := P.nn
  have d := P.sizes r.ready.stop
  refine (d.profiles g h.pair.1).cap.trans ?_
  rw [P.G.height]
  have q := (show P.G.Q g ≤ P.N^P.L.nu*P.G.Q e from v.trans
    (mul_le_mul_of_nonneg_right r.scale (P.G.QQ _).le))
  refine le_trans (mul_le_mul d.small (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (P.G.QQ g).le q 2) p.le)
      (pow_le_pow_left₀ (P.G.θ_pos g).le h.mild 2) (sq_nonneg _) (by positivity))
    (by positivity) (by positivity)) ?_
  rw [mul_pow,←Real.rpow_mul_natCast p.le,←Real.rpow_mul_natCast p.le]
  rw [←mul_assoc P.N, mul_right_comm _ (P.G.Q e^2), ←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [show P.G.N = P.N from rfl,mul_comm P.N (P.N ^ _),←Real.rpow_add_one p.ne',←Real.rpow_add p,←Real.rpow_add p]
  refine Real.rpow_le_rpow_of_exponent_le P.one ?_
  have a := r.nu
  have b := r.rho
  unfold LocalTestParams.chi
  rw [eq] at a b
  norm_num [mu₁,iota] at a b ⊢
  linarith only [a,b]
end Room


end
end NewtonI.TwoChords.Residence

