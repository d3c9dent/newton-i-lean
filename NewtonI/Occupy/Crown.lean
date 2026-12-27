import NewtonI.Occupy.Field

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


lemma triangle (gi : key g = s(j,z)) (w : key e = s(i,j)) (v : key f = s(i,z))
    (ng : ¬P.P.tiny g) : Fast P e g ∨ Fast P f g := by
  have k : P.G.Q g ≤ 1 := (P.G.path g).scale_upper _ (P.G.path g).zero
  unfold Fast
  by_contra! h
  have x (a b : Fin A.n) (m : P.P.qAt a b 0 < 1) :
      P.P.r a b 0 + ‖P.P.v a b 0‖ ≤ P.P.qAt a b 0 := by
    change _ ≤ Pair.q A.n _ _
    rw [Pair.q_eq m (le_refl (P.P.qAt a b 0))]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have y := transport P w 0
  have u := transport P v 0
  have l : P.P.qAt i j 0 = P.G.Q e := y.2.2
  have t : P.P.qAt i z 0 = P.G.Q f := u.2.2
  have a := x i j (by rw [l]; linarith only [k,h.1])
  have b := x i z (by rw [t]; linarith only [k,h.2])
  rw [l] at a
  rw [t] at b
  have d : P.P.r j z 0 ≤ P.P.r j i 0 + P.P.r i z 0 :=
    norm_sub_le_norm_sub_add_norm_sub (P.P.X j 0) (P.P.X i 0) (P.P.X z 0)
  have c : ‖P.P.v j z 0‖ ≤ ‖P.P.v j i 0‖ + ‖P.P.v i z 0‖ :=
    norm_sub_le_norm_sub_add_norm_sub (P.P.V j 0) (P.P.V i 0) (P.P.V z 0)
  rw [(opposite P i j 0).1,(transport P gi 0).1] at d
  rw [(opposite P i j 0).2.1,(transport P gi 0).2.1] at c
  have eq : P.G.Q g ≤ 2*(P.P.r g.l g.r 0 + ‖P.P.v g.l g.r 0‖) := genuine ng
  linarith only [a,b,d,c,eq,h.1,h.2,P.G.QQ g]

namespace Field
variable (d₁ : Field bg P μ S o)
include d₁

lemma remote (b : e.l ∈ S ∧ e.r ∈ S) (m : some e ≠ o) (h : ¬TightEdge P e) :
    ∃ g, o = some g ∧ e.Adj g ∧ ¬Fast P e g := by
  by_contra! z
  exact h (d₁.isolate b m fun g u adj => .inr (z _ u adj))

lemma paired (x : i ∈ S) (a : j ∈ S) (b : z ∈ S)
    (w : key e = s(i,j)) (t : key f = s(i,z)) (ne : j ≠ z)
    (m : some e ≠ o) (l : some f ≠ o) (d : ∀ g, o = some g → i ≠ g.l ∧ i ≠ g.r) :
    TightEdge P e ∨ TightEdge P f := by
  by_contra! u
  obtain ⟨g,v,ad,r₁⟩ := d₁.remote (touch w x a) m u.1
  obtain ⟨g',v',ad',r₂⟩ := d₁.remote (touch t x b) l u.2
  obtain rfl := Option.some.inj (v'.symm.trans v)
  have ds := d _ v
  have endpt {e : Physical.Edge A.n} {j : Fin A.n} (p : key e = s(i,j)) (q : e.Adj g') :
      g'.touch j := by
    have k := q.2
    rcases ends p with ⟨l₁,l₂⟩|⟨l₁,l₂⟩ <;> unfold Edge.touch at * <;>
      rw [l₁,l₂] at k <;> tauto
  have ag := Edge.ext (endpt w ad) (endpt t ad') ne
  have gi : key g' = s(j,z) := by rw [ag,key_make]
  exact (triangle gi w t (d₁.apex _ v).2.pair.2).elim r₁ r₂
end Field


end
end NewtonI.TwoChords.Residence
