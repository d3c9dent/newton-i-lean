import NewtonI.Occupy.Paid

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
include field c ck in
theorem l_pairkernel : PairKernel B P K μ C S o := by
  constructor
  · intro i j X Y x y h a b s hs
    exact crude field x y h a b c hs
  · intro i j X Y e p q a b w m rule z x y s hs
    have t := touch w a b
    have l := field.isolate t m fun g eq ad => by
      rcases rule with u|u
      · exact Or.inl (u g eq)
      exact Or.inr ((u g eq).resolve_left (not_not.mpr ad))
    obtain ⟨d,pay⟩ := field.room.aligned ck (field.edge e (.inl t.1) m) l (z.label w)
    exact ⟨pay,strong field.room w l x y c hs d⟩
  · intro i j X Y g Q v w _ lo hi a b s hs
    have h := (field.apex g v).2
    exact strong field.room w ⟨h.pair,h.shallow⟩ a b c hs (hinge_grid field.room lo hi)
  · intro i j z e f g p q u v Q x a d w m t w' m' t' v₀ gi uq
    have wa : key e = s(j,i) := w.trans (Sym2.eq_swap)
    exact (triangle gi wa w' (field.apex g v₀).2.pair.2).imp
      (quick field c ck x a w m t v₀ uq) (quick field c ck a d w' m' t' v₀ uq)
  intro i j z e f p q u v x a b w m t w' m' t' ne ex
  exact (field.paired x a b w w' ne m m' ex).imp
    (paid field ck x a w m t) (paid field ck x b w' m' t')


end
end NewtonI.TwoChords.Residence
