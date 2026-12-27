import CoulombR3.Section3.ResidenceCrown
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

open Spread
variable {bM κ : ℝ} {f g : LocalEdge P}

variable {F : PulseProfile P e.left e.right}

open Anchor
variable (ok : Room r B U A μ n) (h : Facts r B U A P)

open VelocityTest Reduction
variable {b₀ η : ℝ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I D : Full n}
    {S : Set (Fin n)} {o : Option (LocalEdge P)}

variable {D₀ : ℝ}

variable (buf : Buffer U K μ n) (light : ordinary B A μ e)
    (iso : Isolated U B e)

variable (hx : near B P i X E) (hy : near B P j Y E)
    (cx : Moves B X) (cy : Moves B Y) (ep : E ≤ P.N^(-(1/3:ℝ)))

variable (size : Sized r B U K C)

variable (c : Control r B U A K μ C n) (y : Field r B U P A μ S o)

structure Admit (B : ExtendedBackground) (P : GroupSystem n) (μ : ℝ)
    (i : Fin n) (X : ℝ → PhasePoint) : Prop where
  motion : Moves B X
  close : near B P i X (thick μ n)

def Strong (B : ExtendedBackground) (P : GroupSystem n) (μ C : ℝ)
    (X Y : ℝ → PhasePoint) (s q : ℝ) :=
  Speed B P X Y C q ∧ Tight B X Y s (thick μ n) (thin μ n) (C/q)

/-- All the conclusions of l:pairkernel, simultaneously for each possible
pair of comparison trajectories, and on every sub-prefix of its witness. -/
structure PairKernel (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (P : GroupSystem n) (A K μ C : ℝ) (S : Set (Fin n)) (o : Option (LocalEdge P)) : Prop where
  all : ∀ {i j} {X Y : ℝ → PhasePoint}, i ∈ S → j ∈ S → i ≠ j →
    Admit B P μ i X → Admit B P μ j Y → ∀ s ≤ P.t₁,
    Speed B P X Y C 1 ∧ Tight B X Y s (thick μ n) (thin μ n) (C*(n:ℝ)^(1/3:ℝ))
  direct : ∀ {i j : Fin n} {X Y : ℝ → PhasePoint} {e : LocalEdge P} {p q : ℝ},
    i ∈ S → j ∈ S → name e = s(i,j) → some e ≠ o →
    (ranges B A o ∨ ∀ g, o = some g → ¬ e.Adj g ∨ Fast r B e g) →
    Test P i j K p q → Admit B P μ i X → Admit B P μ j Y → ∀ s ≤ P.t₁,
    base μ n ≤ p*q ∧ Strong B P μ C X Y s q
  fixed : ∀ {i j : Fin n} {X Y : ℝ → PhasePoint} {g : LocalEdge P} {Q : ℝ},
    o = some g → name g = s(i,j) → 0 < Q → g.initialScale ≤ Q → Q ≤ 2*g.initialScale →
    Admit B P μ i X → Admit B P μ j Y → ∀ s ≤ P.t₁, Strong B P μ C X Y s Q
  crown : ∀ {i j z} {e f g : LocalEdge P} {p q u v Q : ℝ}, i ∈ S → j ∈ S → z ∈ S →
    name e = s(i,j) → some e ≠ o → Test P i j K p q →
    name f = s(j,z) → some f ≠ o → Test P j z K u v →
    o = some g → name g = s(i,z) → Q ≤ 2*g.initialScale →
    paysFast r B U K μ n Q p q ∨ paysFast r B U K μ n Q u v
  adjacent : ∀ {i j z} {e f : LocalEdge P} {p q u v : ℝ}, i ∈ S → j ∈ S → z ∈ S →
    name e = s(i,j) → some e ≠ o → Test P i j K p q →
    name f = s(i,z) → some f ≠ o → Test P i z K u v → j ≠ z →
    (∀ g, o = some g → i ≠ g.left ∧ i ≠ g.right) →
    base μ n ≤ p*q ∨ base μ n ≤ u*v

include c y in
theorem passage : PairKernel r B U P A K μ C S o := by
  have pn := (physical y.facts.pr.first).size
  have ep : thick μ n ≤ P.N^(-(1/3:ℝ)) := by rw [pn];exact c.thick_le
  have hp := c.cutoffs.pos
  constructor
  · intro i j X Y a _ ij x u s hs
    simpa only [pn] using crude y.facts x.close u.close x.motion u.motion ep c.sized ij (y.phase a ij) hp hs
  · intro i j X Y e p q a b w m rule z x u s hs
    have d := touch w a b
    have iso := y.isolate d m (by
      intro g v adj
      rcases rule with first|other
      · exact .inl (first _ v)
      exact .inr ((other _ v).resolve_left (not_not.mpr adj)))
    obtain ⟨v,_,z⟩ := normal c.room y.facts c.buf (y.edge _ (.inl d.1) m) iso
      x.close u.close x.motion u.motion ep c.sized w z hp hs
    exact ⟨by rwa [pn] at v,z⟩
  · intro i j X Y g Q apex w qp a b x u s hs
    have z := (y.apex g apex).2
    exact finer y.facts z.isolated x.close u.close x.motion u.motion ep c.sized w
      (hinge_aligned c.sized.one qp a b)
      (to_pair w (c.room.heavy_eq y.facts z)) hp hs
  · intro i j z e f g p q u v Q a b d w m t w' m' t' v₀ gi uq
    rw [←pn]
    exact around c y a b d w m t w' m' t' v₀ gi uq
  intro i j z e f p q u v a b d w m t w' m' t' ne ex
  rw [←pn]
  exact two c y a b d w m t w' m' t' ne ex

theorem lemma_3_27_pairkernel (cl : r.Clocks B U bM) (ap : 0 < A)
    (mp : 0 < μ) (ms : μ ≤ mu₀) (kp : 1 ≤ K) (cp : allowance r B U K ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ P : GroupSystem n, r.Prefixes B A P →
      ∀ {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I D : Full n} {b₀ η : ℝ} {k : ℕ},
      Grown r B A b₀ η k (labels hn hc) I D → η ≤ μ →
      ∀ o : Option (LocalEdge P),
      (∀ j ∈ D.edgeSet, some (labels hn hc j) ≠ o →
        Section3.total B A (labels hn hc) j ≤ (n:ℝ)^μ) →
      (∀ g, o = some g → μ = mu₁ ∧ Hinge B U g) →
      PairKernel r B U P A K μ C D.verts o := by
  filter_upwards [control cl ap mp ms kp cp] with n c P pr hn hc I D b₀ η k g et o cover apex
  exact passage c (c.field pr (boundary g et cover (physical pr.first).size) apex)

end Residence

end
end CoulombR3.Section3.TwoChords
