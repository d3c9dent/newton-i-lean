import CoulombR3.Section2.ReduceTree
import CoulombR3.Section2.ReduceBudget
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

set_option maxHeartbeats 2000000

theorem every_prefix {F : Finset (Sym2 V)} {M N η α b : ℝ} {w : Sym2 V → ℝ}
    {g k : ℕ} (hn : 1 < N) (hm : 1 ≤ M) (ha : 0 < α) (hb : 0 < b) (ht : 0 < η)
    (small : α < 1/10^7*((g:ℝ)+1)^(-4:ℤ))
    (stop : Stops F G N w g (lim g k η)) (seed : Seed N w k J)
    (path : Relation.ReflTransGen (Move N η α b w g k) J A) :
    J ≤ A ∧ A.Connected ∧ A.edgeSet.ncard ≤ lim g k η ∧ seedRank29 F A < g ∧
    loss N w A ≤ loss N w J + 400*((g:ℝ)+1)^3*α ∧
    N^(-(2:ℝ)) ≤ capFactor M w A * ∏ e ∈ edges A, w e ∧
    ∀ L, Move N η α b w g k A L → A.edgeSet.ncard < L.edgeSet.ncard := by
  have inv : ∃ T E r, State N η α w g k J A T E r ∧ r ≤ g ∧ E.card ≤ ⌈100/η⌉₊ := by
    induction path with
    | refl =>
      obtain ⟨x,hx⟩ := seed.1.nonempty
      obtain ⟨D,_,di,dv,dt⟩ := extend (inferInstance : Finite V) seed.1 (singleton_tree x) (by simpa using hx)
      refine ⟨D,∅,0,⟨le_rfl,seed.1,seed.2.1,dt,dv,di,by simp,by simp,by omega,?_,?_⟩,by omega,by simp⟩
      · simpa using seed.2.2.1
      · simp
    | @tail U L _ step ih =>
      obtain ⟨T,E,r,s,rr,ee⟩ := ih
      obtain ⟨sz,cost,_⟩ := size_cost s ha small seed.2.2.2 rr ee
      obtain ⟨rank,heavy⟩ := stop U s.con s.pos sz cost
      obtain ⟨_,T',E',r',s',e',rle⟩ := advance hn ha hb ht s step
      have dr : r < g := by
        have z := s.count
        unfold d at z
        unfold seedRank29 at rank
        rw [Nat.card_coe_set_eq] at rank
        omega
      have el : E.card < ⌈100/η⌉₊ := by
        have z := (lt_div_iff₀ ht).mpr (heavy T s.inside s.tree E s.kept η s.heavy)
        exact_mod_cast z.trans_le (Nat.le_ceil (100/η))
      exact ⟨T',E',r',s',by omega,by omega⟩
  obtain ⟨T,E,r,s,rr,ee⟩ := inv
  obtain ⟨sz,cost,inc⟩ := size_cost s ha small seed.2.2.2 rr ee
  exact ⟨s.sub,s.con,sz,(stop A s.con s.pos sz cost).1,inc,
    (Real.rpow_le_rpow_of_exponent_le hn.le (show -(2:ℝ) ≤ -loss N w A by linarith)).trans
      (capFactor_mul_prod_ge_negContrib hm hn w A s.pos),
    fun _ step => (advance hn ha hb ht s step).1⟩

theorem terminates {F : Finset (Sym2 V)} {N η α b : ℝ} {w : Sym2 V → ℝ}
    {g k : ℕ} (hn : 1 < N) (ha : 0 < α) (hb : 0 < b) (ht : 0 < η)
    (small : α < 1/10^7*((g:ℝ)+1)^(-4:ℤ))
    (stop : Stops F G N w g (lim g k η)) (seed : Seed N w k J)
    (X : ℕ → G.Subgraph) (start : X 0 = J) :
    ∃ i ≤ lim g k η, ¬ Move N η α b w g k (X i) (X (i+1)) := by
  by_contra! all
  have inv (i : ℕ) (h : i ≤ lim g k η) :
      Relation.ReflTransGen (Move N η α b w g k) J (X i) ∧ i ≤ (X i).edgeSet.ncard := by
    induction i with
    | zero => rw [start]; exact ⟨.refl,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨p,l⟩ := ih (by omega)
      have step := all i (by omega)
      have inc := (every_prefix hn le_rfl ha hb ht small stop seed p).2.2.2.2.2.2 _ step
      exact ⟨p.tail step,by omega⟩
  obtain ⟨p,l⟩ := inv _ le_rfl
  have step := all _ le_rfl
  have inc := (every_prefix hn le_rfl ha hb ht small stop seed p).2.2.2.2.2.2 _ step
  have fin := (every_prefix hn le_rfl ha hb ht small stop seed (p.tail step)).2.2.1
  omega

end
end CoulombR3.Section2.Reduction

