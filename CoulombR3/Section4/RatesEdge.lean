import CoulombR3.Section4.RatesChoose
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section4.Rates
open Section1 Section2 Section2.Sync Section2.Particles Section3
open Section3.Diagonal Section3.Orbit Section3.Coordinates
open Section3.FirstEquality Section3.Specification Section3.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : ExtendedBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  firstRank Sync.size

open SimpleGraph Stop
variable {f : Sym2 (Fin n) → LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {v : Sym2 (Fin n) → ℝ} {u : Fin n → Fin n → ℝ}
    {M L N : ℝ} {m : ℕ} {w : Sym2 (Fin n) → Fin m → ℝ}

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Stamp (n m : ℕ) := ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin m)

namespace Pair
variable (p : Pair n)
def name := s(p.val.1,p.val.2)
lemma inj : Injective (name (n:=n)) := by
  rintro ⟨⟨a,b⟩,h⟩ ⟨⟨x,y⟩,k⟩ eq
  change a < b at h
  change x < y at k
  change s(a,b) = s(x,y) at eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  exact (lt_asymm h k).elim

lemma valid : IsArmFamily p.val.1 {Sum.inl p.val.2} := by
  simp [IsArmFamily,Arm.ValidFrom,Arm.vertices,Arm.Distinct,p.property.ne]

def graph : Full n := armTree p.valid
lemma conn : p.graph.Connected := connected p.valid
lemma acyclic : p.graph.coe.IsAcyclic := ac_of_card p.conn (arms_card p.valid).1
lemma edges : p.graph.edgeSet = {p.name} := by
  rw [graph,arms_edges]
  simp [links,name]

def stamp (j : Fin m) : Stamp n m := ⟨{
    sub := p.graph
    stamp := fun e => if e = p.name then some j else none
    stamp_support := by
      intro e
      rw [p.edges]
      split <;> simp_all
  },p.conn⟩

lemma stamped_inj : Injective (fun q : Pair n × Fin m => stamp q.1 q.2) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have eq : p.graph.edgeSet = q.graph.edgeSet :=
    congrArg (fun X : Stamp n m => X.1.sub.edgeSet) h
  rw [p.edges,q.edges,Set.singleton_eq_singleton_iff] at eq
  have a := inj eq
  subst q
  have b := congrArg (fun X : Stamp n m => X.1.stamp p.name) h
  simp only [stamp,ite_true,Option.some.injEq] at b
  rw [b]

lemma count_edge (j : Fin m) : edgeCount (p.stamp j).1 = 1 := by
  rw [edgeCount_eq_ncard]
  change p.graph.edgeSet.ncard = _
  rw [p.edges,Set.ncard_singleton]

lemma rank (F : Finset (Sym2 (Fin n))) (j : Fin m) :
    stampedRank F (p.stamp j).1 ≤ 1 := by
  rw [stampedRank_eq_cycleRank_add F (p.stamp j)]
  have u : cycleRank (p.stamp j).1 = 0 := by
    rw [cycleRank,edgeCount_eq_ncard,vertexCount_eq_natCard]
    change p.graph.edgeSet.ncard + 1 - Nat.card p.graph.verts = 0
    rw [Nat.card_coe_set_eq]
    exact Nat.sub_eq_zero_of_le (arms_card p.valid).1.le
  rw [u,zero_add]
  change (p.graph.edgeSet ∩ (F : Set _)).ncard ≤ 1
  rw [p.edges]
  exact (Set.ncard_le_ncard Set.inter_subset_left).trans_eq (Set.ncard_singleton _)

lemma bill (j : Fin m) (D Z L : ℝ) (mp : 0 < M) (l : ∀ e, 0 ≤ v e)
    (w : Sym2 (Fin n) → Fin m → ℝ) :
    Real.exp (1/(D^2*L)) * weightP M D Z L v w (p.stamp j) = w p.name j := by
  have var : stampVariation (p.stamp j).1 = 0 :=
    variation_depth_two _ ⟨p.conn.coe,p.acyclic⟩ (root p.valid) (ball p.valid)
  have cap : capFactor M v (p.stamp j).1.sub = 1 :=
    capFactor_eq_one_of_isAcyclic mp v p.graph p.acyclic (fun e _ => l e)
  have ed : edgeFinset (p.stamp j).1 = {p.name} := by
    ext e;rw [Section2.mem_edgeFinset,Finset.mem_singleton];exact Set.ext_iff.mp p.edges e
  rw [weightP,cap,mul_one,←mul_assoc,← Real.exp_add,penaltyS,var,p.count_edge]
  simp only [Nat.cast_one,one_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,
    add_zero,add_neg_cancel,Real.exp_zero,one_mul,edgeWeightProd,ed,Finset.prod_singleton]
  simp [stamp]

end Pair

end
end CoulombR3.Section4.Rates
