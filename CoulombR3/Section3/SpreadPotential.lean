import CoulombR3.Section3.LagTheorem
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

variable {S : Finset (Sym2 V)} {u v z : V} {e f : Sym2 V} {c t : Sym2 V → ℝ}
    {tree : D.IsTree}

def potential (tree : D.IsTree) (z : V) (c : Sym2 V → ℝ) (x : V → ℝ) (u : V) : ℝ :=
  if h : 0 < D.dist z u then
    let v := treeParent D tree z u h
    potential tree z c x v + c s(u,v) * (x u - x v)
  else 0
termination_by D.dist z u
decreasing_by have := (treeParent_spec D tree z u h).2; omega

lemma potential_step (tree : D.IsTree) (z : V) (c : Sym2 V → ℝ) (x : V → ℝ)
    (h : D.Adj u v) (l : D.dist z u = D.dist z v + 1) :
    potential tree z c x u - potential tree z c x v = c s(u,v) * (x u - x v) := by
  have a : 0 < D.dist z u := by omega
  have eq : treeParent D tree z u a = v :=
    (exists_unique_treeParent D tree z u a).unique (treeParent_spec D tree z u a) ⟨h,l.symm⟩
  rw [potential,dite_eq_left a]
  simp [eq]

lemma potential_adj (tree : D.IsTree) (z : V) (c : Sym2 V → ℝ) (x : V → ℝ)
    (h : D.Adj u v) :
    potential tree z c x u - potential tree z c x v = c s(u,v) * (x u - x v) := by
  rcases tree.dist_eq_dist_add_one_of_adj z h with l|l
  · exact potential_step tree z c x h l
  rw [Sym2.eq_swap]
  linarith [potential_step tree z c x h.symm l]

lemma potential_path (tree : D.IsTree) (z : V) (c : Sym2 V → ℝ) (x : V → ℝ)
    (p : D.Walk u v) (a : ℝ) (h : ∀ e ∈ p.edges, c e = a) :
    potential tree z c x u - potential tree z c x v = a * (x u - x v) := by
  induction p with
  | nil => simp
  | @cons i j k b q ih =>
    rw [Walk.edges_cons] at h
    have h' := potential_adj tree z c x b
    rw [h _ List.mem_cons_self] at h'
    linarith [ih fun e m => h e (List.mem_cons_of_mem _ m)]

def Exact (S : Finset (Sym2 V)) (c : Sym2 V → ℝ) :=
  ∀ x : V → ℝ, ∃ y : V → ℝ, ∀ u v, s(u,v) ∈ S → y u - y v = c s(u,v)*(x u-x v)

lemma exact_of_paths (tree : D.IsTree)
    (h : ∀ u v, s(u,v) ∈ S → ¬D.Adj u v →
      ∀ e ∈ (treePath D tree u v).edges, c e = c s(u,v)) : Exact S c := by
  obtain ⟨z⟩ := tree.connected.nonempty
  intro x
  refine ⟨potential tree z c x,fun u v m => ?_⟩
  by_cases b : D.Adj u v
  · exact potential_adj tree z c x b
  exact potential_path tree z c x _ _ (h u v m b)

end
end CoulombR3.Section3.Spread
