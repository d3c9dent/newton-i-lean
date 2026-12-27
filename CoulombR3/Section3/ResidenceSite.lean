import CoulombR3.Section3.ResidenceReady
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

/-- A weight bound for every edge incident on the selected component, with
at most the specified exception. In particular this includes non-test pairs. -/
def Boundary (P : GroupSystem n) (B : ExtendedBackground) (A μ : ℝ)
    (S : Set (Fin n)) (o : Option (LocalEdge P)) : Prop :=
  ∀ e : LocalEdge P, e.left ∈ S ∨ e.right ∈ S → some e ≠ o → ordinary B A μ e

lemma boundary (g : Grown r B A b₀ η k (labels hn hc) I D) (em : η ≤ μ)
    (w : ∀ j ∈ D.edgeSet, some (labels hn hc j) ≠ o →
        Section3.total B A (labels hn hc) j ≤ (n:ℝ)^μ) (size : P.N = n) :
    Boundary P B A μ D.verts o := by
  intro e m ne
  unfold ordinary
  rw [size,←name_cost B A hn hc e]
  by_cases d : name e ∈ D.edgeSet
  · exact w _ d (by rwa [name,labels_inverse])
  have pp : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (le_of_not_gt (mt (contained (f:=e) g m) d)).trans
    (Real.rpow_le_rpow_of_exponent_le pp em)

lemma boundary_high (g : Grown r B A b₀ η k (labels hn hc) I D) (em : η ≤ mu₁)
    (s : Only B A hn hc D e) (size : P.N = n) :
    Boundary P B A mu₁ D.verts (some e) := by
  apply boundary g em _ size
  intro j m ne
  exact s.next _ m (by rintro rfl; exact ne (by rw [name,labels_inverse]))

lemma labels_at (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (ne : i ≠ j) :
    name (labels hn hc s(i,j)) = s(i,j) :=
  labels_spec _ _ _ (by simpa [Sym2.mk_isDiag_iff] using ne)

lemma same_at (w : name e = s(i,j)) :
    e.left = i ∧ e.right = j ∨ e.left = j ∧ e.right = i :=
  Sym2.eq_iff.mp w

lemma reading (w : name e = s(i,j)) : e.initialScale = P.qScale i j 0 := by
  unfold LocalEdge.initialScale
  rcases Sym2.eq_iff.mp w with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y]
  exact congrFun (P.qScale_symm ..) _

lemma to_pair (w : name e = s(i,j)) (l : equivalent P e.left e.right) :
    equivalent P i j := by
  rcases Sym2.eq_iff.mp w with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at l
  · exact l
  unfold equivalent GroupSystem.r GroupSystem.vRel at *
  rwa [P.qScale_symm j i,norm_sub_rev (P.x j 0),norm_sub_rev (P.v j 0)] at l

lemma touch (w : name e = s(i,j)) (l : i ∈ S) (x : j ∈ S) :
    e.left ∈ S ∧ e.right ∈ S := by
  rcases Sym2.eq_iff.mp w with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> exact ⟨by assumption,by assumption⟩

lemma touch_adj (l : e.left ∈ S ∧ e.right ∈ S) (a : e.Adj f) : f.left ∈ S ∨ f.right ∈ S := by
  obtain ⟨i,j⟩ := l
  rcases a.2 with x|x|x|x
  · exact .inl (x ▸ i)
  · exact .inr (x ▸ i)
  · exact .inl (x ▸ j)
  · exact .inr (x ▸ j)

end Residence

end
end CoulombR3.Section3.TwoChords
