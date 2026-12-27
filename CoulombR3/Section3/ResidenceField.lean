import CoulombR3.Section3.ResidenceCross
import CoulombR3.Section3.ResidenceSite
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

structure Field (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (P : GroupSystem n) (A μ : ℝ) (S : Set (Fin n)) (o : Option (LocalEdge P)) : Prop where
  room : Room r B U A μ n
  facts : Facts r B U A P
  edge : Boundary P B A μ S o
  ms : μ ≤ mu₀
  apex : ∀ g, o = some g → μ = mu₁ ∧ Hinge B U g
  cut : (4*rawC B r)^2 * (n:ℝ)^(1-3*iota₀) ≤ (n:ℝ)^(1-iota₀/2)

def ranges (B : ExtendedBackground) (A : ℝ) (o : Option (LocalEdge P)) :=
  ∀ g, o = some g → FirstRange B A g

namespace Field
variable (y : Field r B U P A μ S o)
include y

lemma phase (x : i ∈ S) (ij : i ≠ j) :
    equivalent P i j := by
  let a := labels y.room.n3 (prefix_info y.facts.pr.first).1 s(i,j)
  have w : name a = s(i,j) := labels_at _ _ ij
  apply to_pair w
  by_cases m : o = some a
  · exact y.room.heavy_eq y.facts (y.apex _ m).2
  have l : a.left ∈ S ∨ a.right ∈ S := by
    rcases same_at w with ⟨v,_⟩|⟨_,v⟩
    · exact .inl (v ▸ x)
    exact .inr (v ▸ x)
  exact y.room.light_eq y.facts (y.edge a l (Ne.symm m))

lemma isolate (x : e.left ∈ S ∧ e.right ∈ S) (m : some e ≠ o)
    (s : ∀ g, o = some g → e.Adj g → FirstRange B A g ∨ Fast r B e g) :
    Isolated U B e := by
  apply y.room.small P y.facts.pr e
  intro f adj
  have l := y.edge _ (.inl x.1) m
  by_cases a : o = some f
  · obtain ⟨v,b⟩ := y.apex _ a
    rcases s f a adj with t|t
    · exact y.room.first y.facts l v t
    exact y.room.fast y.facts b y.cut t
  exact y.room.other y.facts l y.ms (y.edge _ (touch_adj x adj) (Ne.symm a))

lemma gain (x : e.left ∈ S ∧ e.right ∈ S) (m : some e ≠ o) (s : ranges B A o) :
    Isolated U B e :=
  y.isolate x m fun _ a _ => Or.inl (s _ a)

lemma remote (x : e.left ∈ S ∧ e.right ∈ S) (m : some e ≠ o)
    (u : ¬ Isolated U B e) :
    ∃ g, o = some g ∧ e.Adj g ∧ ¬Fast r B e g := by
  by_contra! v
  exact u (y.isolate x m fun g w p => .inr (v g w p))

lemma paired (x : i ∈ S) (a : j ∈ S) (b : z ∈ S)
    (w : name e = s(i,j)) (t : name f = s(i,z)) (ne : j ≠ z)
    (m : some e ≠ o) (l : some f ≠ o) (d : ∀ g, o = some g → i ≠ g.left ∧ i ≠ g.right) :
    Isolated U B e ∨ Isolated U B f := by
  by_contra! u
  obtain ⟨g,v,ad,r₁⟩ := y.remote (touch w x a) m u.1
  obtain ⟨g',v',ad',r₂⟩ := y.remote (touch t x b) l u.2
  have eq := Option.some.inj (v'.symm.trans v)
  subst g'
  have ds := d _ v
  have gj : j = g.left ∨ j = g.right := by
    rcases same_at w with ⟨p,q⟩|⟨p,q⟩ <;> unfold LocalEdge.Adj at ad <;> rw [p,q] at ad <;> tauto
  have gz : z = g.left ∨ z = g.right := by
    rcases same_at t with ⟨p,q⟩|⟨p,q⟩ <;> unfold LocalEdge.Adj at ad' <;> rw [p,q] at ad' <;> tauto
  have atg : name g = s(j,z) := by
    rcases gj with p|p <;> rcases gz with q|q
    · exact (ne (p.trans q.symm)).elim
    · rw [p,q];rfl
    · rw [p,q,Sym2.eq_swap];rfl
    exact (ne (p.trans q.symm)).elim
  have ji : j ≠ i := by rcases gj with p|p <;> rw [p] <;> exact Ne.symm (by tauto)
  have iz : i ≠ z := by rcases gz with p|p <;> rw [p] <;> tauto
  have r₃ := y.facts.triangle ji iz (y.phase a ne)
  rw [P.qScale_symm j i] at r₃
  unfold Fast at r₁ r₂
  rw [reading atg,reading w] at r₁
  rw [reading atg,reading t] at r₂
  exact r₃.elim r₁ r₂

end Field
end Residence

end
end CoulombR3.Section3.TwoChords
