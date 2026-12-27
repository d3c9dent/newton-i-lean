import CoulombR3.Section3.ResidenceJoint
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

def paysFast (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (K μ N Q p q : ℝ) := base μ N ≤ p*q ∧ Q ≤ 8*rawC B r*Gain U K*q

include c y
lemma quick (x : i ∈ S) (a : j ∈ S) (w : name e = s(i,j)) (m : some e ≠ o)
    (t : Test P i j K p q) (v : o = some g) (uq : Q ≤ 2*g.initialScale) (l : Fast r B e g) :
    paysFast r B U K μ P.N Q p q := by
  have fo := touch w x a
  have z := y.isolate fo m (fun g' e' _ => Or.inr
    (by rw [←Option.some.inj (v.symm.trans e')];exact l))
  have lt := y.edge e (.inl fo.1) m
  obtain ⟨r₁,pay⟩ := aligned c.room y.facts c.buf lt z (t.label w)
  have k : 0 ≤ 4*rawC B r := by linarith [rawC_one B r]
  exact ⟨pay,by unfold Fast at l;linarith only [uq,l,mul_le_mul_of_nonneg_left r₁.right k]⟩

lemma around (x : i ∈ S) (a : j ∈ S) (d : z ∈ S) (w : name e = s(i,j)) (m : some e ≠ o)
    (t : Test P i j K p q) (w' : name f = s(j,z)) (m' : some f ≠ o)
    (t' : Test P j z K u v) (v₀ : o = some g) (gi : name g = s(i,z))
    (uq : Q ≤ 2*g.initialScale) :
    paysFast r B U K μ P.N Q p q ∨ paysFast r B U K μ P.N Q u v := by
  have b := y.facts.triangle (distinct w) (distinct w') (y.phase x (distinct gi))
  rw [←reading gi,←reading w,←reading w'] at b
  exact b.imp (quick c y x a w m t v₀ uq) (quick c y a d w' m' t' v₀ uq)

lemma paid (x : i ∈ S) (a : j ∈ S) (w : name e = s(i,j)) (m : some e ≠ o)
    (t : Test P i j K p q) (l : Isolated U B e) :
    base μ P.N ≤ p*q := by
  have h := y.edge e (.inl (touch w x a).1) m
  exact (aligned c.room y.facts c.buf h l (t.label w)).2

lemma two (x : i ∈ S) (a : j ∈ S) (d : z ∈ S) (w : name e = s(i,j)) (m : some e ≠ o)
    (t : Test P i j K p q) (w' : name f = s(i,z)) (m' : some f ≠ o)
    (z₁ : Test P i z K u v) (ne : j ≠ z) (ex : ∀ g, o = some g → i ≠ g.left ∧ i ≠ g.right) :
    base μ P.N ≤ p*q ∨ base μ P.N ≤ u*v :=
  (y.paired x a d w w' ne m m' ex).imp (paid c y x a w m t) (paid c y x d w' m' z₁)
end Residence

end
end CoulombR3.Section3.TwoChords
