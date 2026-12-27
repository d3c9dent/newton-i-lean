import CoulombR3.Section3.LagChange
import CoulombR3.Section3.LagPair
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Lag
open Section1 Section2 SimpleGraph TreeVolume VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : ExtendedBackground} {data : RoughFieldData B.Tbar B.T} {L : RoughSpatialField}

/-- An oriented simple cycle. Edge i joins vertex i to its predecessor. -/
structure Circuit (V : Type) [Fintype V] where
  pred : Equiv.Perm V
  size : 3 ≤ Fintype.card V
  reach : ∀ i j, ∃ k < Fintype.card V, pred^[k] i = j

namespace Circuit
variable (c : Circuit V)
def after (i : V) := c.pred.symm i
def trail (i : V) := (Finset.univ.erase i).erase (c.after i)
lemma index (i : V) :
    Bijective (fun k : Fin (Fintype.card V) => c.pred^[k.val] i) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,Fintype.card_fin _⟩
  intro j
  obtain ⟨k,l,h⟩ := c.reach i j
  exact ⟨⟨k,l⟩,h⟩

lemma no_return (i : V) (p : 0 < n) (h : n < Fintype.card V) : c.pred^[n] i ≠ i := by
  intro e
  have t : (⟨n,h⟩ : Fin (Fintype.card V)) = ⟨0,by omega⟩ := (c.index i).1 e
  exact p.ne' (congrArg Fin.val t)

lemma ne (i : V) : c.pred i ≠ i :=
  c.no_return i (by decide : 0 < 1) (by have := c.size; omega)

@[simp] lemma before_after (i : V) : c.pred (c.after i) = i := c.pred.apply_symm_apply i
@[simp] lemma after_before (i : V) : c.after (c.pred i) = i := c.pred.symm_apply_apply i

lemma after_ne (i : V) : c.after i ≠ i := by
  intro h
  exact c.ne i ((congrArg c.pred h.symm).trans (c.before_after _))

lemma short (i : V) (p : 0 < n) (h : n + 1 < Fintype.card V) :
    c.pred^[n] i ∈ c.trail i := by
  simp only [trail,Finset.mem_erase,Finset.mem_univ,and_true]
  refine ⟨fun e => c.no_return i (Nat.succ_pos n) h ?_,c.no_return i p (by omega)⟩
  rw [iterate_succ_apply',e,before_after]

lemma last (i : V) {k : ℕ} (h : k+1=Fintype.card V) : c.pred^[k] i = c.after i := by
  obtain ⟨u,l,m⟩ := c.reach i (c.after i)
  have : u+1 = Fintype.card V := by
    by_contra v
    apply c.no_return i (Nat.succ_pos u) (by omega)
    rw [iterate_succ_apply',m,before_after]
  rwa [show k=u by omega]

lemma span_index {i j : V} (p : j ∈ c.trail i) :
    ∃ k, 0 < k ∧ k+1 < Fintype.card V ∧ c.pred^[k] i = j := by
  obtain ⟨u,l,rfl⟩ := c.reach i j
  simp only [trail,Finset.mem_erase,Finset.mem_univ,and_true] at p
  refine ⟨u,Nat.pos_of_ne_zero fun e => p.2 (by simp [e]),?_,rfl⟩
  exact lt_of_le_of_ne l (fun m => p.1 (c.last i m))

lemma branches {s : Finset V} (i : V) (h : i ∉ s) : Branches c.pred s := by
  intro t sub m
  by_contra! a
  obtain ⟨j,k⟩ := m
  obtain ⟨u,l,rfl⟩ := c.reach j i
  apply h
  apply sub
  clear h l
  induction u with
  | zero => exact k
  | succ n ih => rw [iterate_succ_apply'];exact a _ ih

lemma chain (i : V) : Branches c.pred (c.trail i) := c.branches i (by simp [trail])
end Circuit

end
end CoulombR3.Section3.Lag
