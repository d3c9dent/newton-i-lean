import CoulombR3.Section3.RetainOrientation
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoreGraph Lag FirstEquality
open SimpleGraph.Walk Reduction.Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {p : G.Walk x y} {q : G.Walk y x} {c : G.Walk x x} {n k : ℕ}
    {τ : Sym2 V → ℝ} {d a b : ℝ}

namespace CoreGraph

def Wide (E : Finset (Sym2 V)) (τ : Sym2 V → ℝ) (d : ℝ) : Prop :=
  ∃ e ∈ E, ∃ f ∈ E, d ≤ |τ e - τ f|

lemma Wide.monotone (h : Wide E τ d) (s : E ⊆ F) (l : a ≤ d) : Wide F τ a := by
  obtain ⟨e,m,f,n,t⟩ := h
  exact ⟨_,s m,_,s n,l.trans t⟩

lemma Wide.split (h : Wide E τ d) (s : E ⊆ F ∪ H) (t : ∃ e, e ∈ F ∧ e ∈ H) :
    Wide F τ (d/2) ∨ Wide H τ (d/2) := by
  obtain ⟨e,m,f,n,d₀⟩ := h
  obtain ⟨i,hi,hj⟩ := t
  have test (w) (q : w ∈ E) (z : d/2 ≤ |τ w - τ i|) :
      Wide F τ (d/2) ∨ Wide H τ (d/2) := by
    rcases Finset.mem_union.mp (s q) with j|j
    · exact .inl ⟨w,j,i,hi,z⟩
    exact .inr ⟨w,j,i,hj,z⟩
  by_cases q : d/2 ≤ |τ e - τ i|
  · exact test e m q
  refine test f n ?_
  linarith [abs_sub_le (τ e) (τ i) (τ f),abs_sub_comm (τ i) (τ f)]

def octave (d : ℝ) (n : ℕ) := 2^n * (d/2)

lemma Ring.band (l : Ring G) (h : Wide l.arcs τ d) (p : 0 < d)
    (ok : ∀ e ∈ l.arcs, τ e ∈ Kick.span B) (hc : 4 ≤ a) :
    ∃ n, octave d n ≤ 1 ∧ Lag.window B a (octave d n) (τ ∘ l.label) := by
  obtain ⟨e,m,f,t,h⟩ := h
  obtain ⟨i,hi,hi'⟩ := Finset.exists_max_image l.arcs τ ⟨e,m⟩
  obtain ⟨j,hj,hj'⟩ := Finset.exists_min_image l.arcs τ ⟨f,t⟩
  have dom (x) (hx : x ∈ l.arcs) (y) (hy : y ∈ l.arcs) : |τ x-τ y| ≤ τ i-τ j :=
    abs_le.mpr (by constructor <;> linarith [hi' x hx,hi' y hy,hj' x hx,hj' y hy])
  have q := h.trans (dom _ m _ t)
  obtain ⟨n,lw,up⟩ := exists_nat_pow_near ((one_le_div p).mpr q) (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ p] at lw
  rw [div_lt_iff₀ p,pow_succ] at up
  have m₁ := ok _ hi
  have m₂ := ok _ hj
  have w : 0 < octave d n := by unfold octave;positivity
  refine ⟨n, ?_,fun x => ok _ (l.in_arcs x),?_,?_⟩
  · unfold octave
    linarith [m₁.2,m₂.1,B.hT_le_one,B.hTbar_le]
  · obtain ⟨x,rfl⟩ := l.from_label hi
    obtain ⟨y,rfl⟩ := l.from_label hj
    refine ⟨x,y,le_trans ?_ (le_abs_self _)⟩
    dsimp [octave];linarith
  · intro x y
    refine (dom _ (l.in_arcs x) _ (l.in_arcs y)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right hc w.le))
    unfold octave;linarith

end CoreGraph

end
end CoulombR3.Section3.TwoChords
