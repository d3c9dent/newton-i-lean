-- Adapted from CoulombR3/Section3/SpreadStem.lean for Newton-I §8.7.
import NewtonI.Spread.Rim
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

variable {S : Finset (Sym2 V)} {u v z : V} {e f : Sym2 V} {c t : Sym2 V → ℝ}
    {tree : D.IsTree}
open Reduction.Blocks

variable {y : V} {i j b : ℕ}
def stem (tree : D.IsTree) (u v y : V) :=
  if h : 0 < D.dist u y then treeParent D tree u y h else v

lemma begin_stem (tree : D.IsTree) (u v : V) : stem tree u v u = v := by simp [stem]

lemma first_stem (p : 0 < D.dist u z) :
    stem tree u v z = treeParent D tree u z p := by rw [stem,dite_eq_left p]

lemma far_pos (tree : D.IsTree) (n : z ≠ u) : 0 < D.dist u z :=
  Nat.pos_of_ne_zero fun h => n (tree.connected.dist_eq_zero_iff.mp h).symm

lemma stem_cut (tree : D.IsTree) (u v : V) (s : Finset V) (a : u ∉ s) :
    CoulombR3.Section3.Lag.Branches (stem tree u v) s := by
  intro t l h
  obtain ⟨y,b,m⟩ := Finset.exists_min_image _ (D.dist u) h
  have p := far_pos tree (show y ≠ u from fun g => a (g ▸ l b))
  refine ⟨y,b,?_⟩
  rw [first_stem p]
  intro n
  have := (treeParent_spec D tree u y p).2
  have := m _ n
  omega

lemma stem_edge (tree : D.IsTree) (u v z : V) (h : z ≠ u) :
    D.Adj z (stem tree u v z) := by
  rw [first_stem (far_pos tree h)]
  exact (treeParent_spec D tree u z _).1

lemma stem_step (p : D.Walk u v) (h : p.length = D.dist u v)
    (g : i+1 ≤ p.length) :
    stem tree u v (p.getVert (i+1)) = p.getVert i := by
  have d := geodesic_getVert_dist D tree u v p h g
  have a : 0 < D.dist u (p.getVert (i+1)) := by omega
  rw [first_stem a]
  refine (exists_unique_treeParent D tree u _ a).unique (treeParent_spec D tree u _ _)
    ⟨(p.adj_getVert_succ g).symm,?_⟩
  rw [d,geodesic_getVert_dist D tree u v p h (show i ≤ p.length by omega)]

lemma stem_unique (tree : D.IsTree) (u v : V) (h : D.Adj y z)
    (l : D.dist u y = D.dist u z + 1) :
    y ≠ u ∧ stem tree u v y = z := by
  have p : 0 < D.dist u y := by omega
  rw [first_stem p]
  exact ⟨fun e => by subst y; simp at p,
    (exists_unique_treeParent D tree u y p).unique (treeParent_spec D tree u y p) ⟨h,l.symm⟩⟩

end
end NewtonI.Spread
