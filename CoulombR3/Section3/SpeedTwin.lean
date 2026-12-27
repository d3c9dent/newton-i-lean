import CoulombR3.Section3.SpeedProduct
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {I₀ Y : Full n} {k₀ : ℕ} {E₁ E₂ : Finset (Sym2 V)}
    {e f e₀ : Sym2 (Fin n)} {Λ : Sym2 (Fin n) → ℝ}
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k₀ (labels hn hc) I₀ (a.J.map H.hom))

def Two (D : Full n) (Λ : Sym2 (Fin n) → ℝ) (x : ℝ) :=
  ∃ e ∈ D.edgeSet, ∃ f ∈ D.edgeSet, e ≠ f ∧ x ≤ Λ e ∧ x ≤ Λ f

lemma Two.other (a : Two Y Λ x) (j : Sym2 (Fin n)) :
    ∃ e ∈ Y.edgeSet, e ≠ j ∧ x ≤ Λ e := by
  obtain ⟨e,m,f,y,t,h,u⟩ := a
  by_cases g : e = j
  · exact ⟨f,y,g ▸ t.symm,u⟩
  exact ⟨e,m,g,h⟩

lemma Two.extend (a : Two I₀ Λ x) (v : I₀ ≤ Y) : Two Y Λ x := by
  obtain ⟨e,m,f,y,t,h,u⟩ := a
  have sub : I₀.edgeSet ⊆ Y.edgeSet := by
    intro j
    induction j using Sym2.ind with
    | _ u v₁ => exact fun h => v.2 (show I₀.Adj u v₁ from h)
  exact ⟨e,sub m,f,sub y,t,h,u⟩

include vc
lemma two_edges (ap : 0 < A) (gt : coarse r H a.mode < x)
    (g' : coarse r H a.mode < M)
    (p : e ∈ (a.J.map H.hom).edgeSet)
    (l : (n:ℝ)^M ≤ Section3.total B A (labels hn hc) e)
    (pair : Two (a.J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^x))
    (loss : Reduction.loss n (Section3.total B A (labels hn hc)) (a.J.map H.hom) ≤ ζ) :
    inverseTree a.q a.J (Section3.total B A (labels hn hc)) ≤ (n:ℝ)^(ζ-(M+x)) := by
  obtain ⟨j,u,t⟩ := keep_one vc ap g' p l
  obtain ⟨i,b,z,q⟩ := pair.other j
  obtain ⟨k,v,c,y⟩ := keep_next vc ap gt b z q
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine earned vc ap (F:={j,k}) (Finset.insert_subset u (Finset.singleton_subset_iff.mpr v)) ?_ loss
  · rw [Real.rpow_add np,Finset.prod_pair y.symm]
    exact mul_le_mul t c (by positivity) ((by positivity : (0:ℝ) ≤ (n:ℝ)^M).trans t)

lemma one_edge (ap : 0 < A) (gt : coarse r H a.mode < x)
    (p : e ∈ (a.J.map H.hom).edgeSet)
    (l : (n:ℝ)^x ≤ Section3.total B A (labels hn hc) e)
    (loss : Reduction.loss n (Section3.total B A (labels hn hc)) (a.J.map H.hom) ≤ ζ) :
    inverseTree a.q a.J (Section3.total B A (labels hn hc)) ≤ (n:ℝ)^(ζ-x) := by
  obtain ⟨j,u,t⟩ := keep_one vc ap gt p l
  exact earned vc ap (F:={j}) (by simpa using u) (by simpa using t) loss

omit vc in
lemma top_coarse (cut : a.cut = none) : coarse r H a.mode = Restoration.top r := by
  simp [coarse,Given,Route.mode,cut]

omit vc in
lemma inside_le (a : Route r H) : insideCost a.q a.J ≤ 2*r.g :=
  le_trans (Finset.card_le_card fun _ m =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.1⟩) a.bridges

end
end CoulombR3.Section3.VelocityTest
