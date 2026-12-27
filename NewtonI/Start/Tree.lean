import NewtonI.Start.Leaf
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartTree.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


lemma choose_leaf (tr : D.IsTree) {S : Finset (Sym2 V)} (sub : S ⊆ D.edgeFinset)
    (ne : S.Nonempty) :
    ∃ i j, i ≠ j ∧ s(j,i) ∈ S ∧ ∀ e ∈ S.erase s(j,i), i ∉ e := by
  obtain ⟨o⟩ := tr.connected.nonempty
  let vs := Finset.univ.filter fun v : V => ∃ w, s(w,v) ∈ S
  have present {v w : V} (h : s(w,v) ∈ S) : v ∈ vs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,h⟩
  have np : vs.Nonempty := by
    obtain ⟨e,he⟩ := ne
    induction e using Sym2.ind with
    | _ x y => exact ⟨y,present he⟩
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image vs (D.dist o) np
  have par (j : V) (h : s(j,i) ∈ S) : parent tr o i = j ∧ i ≠ j := by
    have a : D.Adj j i := SimpleGraph.mem_edgeFinset.mp (sub h)
    have d := top j (present (w:=i) (by rwa [Sym2.eq_swap]))
    have p := tr.dist_eq_dist_add_one_of_adj o a
    exact ⟨parent_of_near tr a.symm (by omega),a.ne.symm⟩
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
  refine ⟨i,j,(par j hj).2,hj,?_⟩
  intro e he hm
  obtain ⟨hn,he⟩ := Finset.mem_erase.mp he
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.mem_iff.mp hm with rfl|rfl
    · rw [Sym2.eq_swap] at he hn
      exact hn (congrArg (fun v => s(v,_)) ((par y he).1.symm.trans (par j hj).1))
    · exact hn (congrArg (fun v => s(v,_)) ((par x he).1.symm.trans (par j hj).1))

namespace Kernel
variable (g : Kernel F)

lemma peel (l : V ↪ I) {S : Finset (Sym2 V)} {i j : V} (ne : i ≠ j) (mem : s(j,i) ∈ S)
    (none : ∀ e ∈ S.erase s(j,i), i ∉ e) :
    (∫⁻ x, g.product l S x ∂iid F I) ≤
    g.price * ∫⁻ x, g.product l (S.erase s(j,i)) x ∂iid F I := by
  have h := g.leaf (l.injective.ne ne) (g.product_meas l (S.erase s(j,i)))
    (g.product_update l _ i none)
  refine le_trans (le_of_eq (lintegral_congr ?_)) h
  intro x
  exact (Finset.mul_prod_erase _ _ mem).symm

theorem integrate (l : V ↪ I) (tr : D.IsTree)
    (S : Finset (Sym2 V)) (sub : S ⊆ D.edgeFinset) :
    (∫⁻ x, g.product l S x ∂iid F I) ≤ g.price ^ S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp [product]
  obtain ⟨i,j,n,m,a⟩ := choose_leaf tr sub ne
  refine (g.peel l n m a).trans ?_
  have u := ih _ (Finset.erase_ssubset m) ((Finset.erase_subset _ _).trans sub)
  refine (mul_le_mul_right u g.price).trans ?_
  rw [←pow_succ',Finset.card_erase_add_one m]

end Kernel

end
end NewtonI.Start
