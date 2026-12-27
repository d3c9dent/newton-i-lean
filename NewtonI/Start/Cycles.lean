import NewtonI.Start.Threshold
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartCycles.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


open Reduction
variable {b σ ζ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}

lemma connected_two (D : SimpleGraph V) (con : D.Connected) (deg : ∀ v, D.degree v ≤ 2) :
    graphNullity D ≤ 1 := by
  have t := D.sum_degrees_eq_twice_card_edges
  have u : 2 * D.edgeFinset.card ≤ ∑ _v : V, (2:ℕ) := by
    rw [← t]
    exact Finset.sum_le_sum (fun i _ => le_trans (degree_eq _ _ _ _).le (deg i))
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at u
  rw [graphNullity,card_connectedComponent_eq_one_iff.mpr con,Nat.card_eq_fintype_card,
    ←Set.fintypeCard_eq_ncard,D.card_edgeSet]
  omega

lemma no_walk {i j : V} (p : D.Walk i j) (hn : 2 ≤ p.length) (nd : p.edges.Nodup)
    (hg : Good F N A b σ x) (hw : ∀ e ∈ p.edges, N^b ≤ W F N A x e) : False := by
  cases p with
  | nil => simp at hn
  | @cons a u v e q =>
    cases q with
    | nil => simp at hn
    | @cons _ w _ f q =>
      have t : i ≠ w := by
        intro eq; subst w
        simp at nd
      refine hg.1 ⟨u,i,w,t,⟨e.ne.symm,?_⟩,⟨f.ne,?_⟩⟩
      · rw [Sym2.eq_swap]
        exact hw _ (by simp)
      · exact hw _ (by simp)

theorem no_cycle (hg : Good F N A b σ x) (hn : 1 ≤ N)
    (G : SimpleGraph V) (q : Sym2 V → ℝ → ℝ) (k : ℕ)
    {a b' : ℝ} (ha : a ≤ 1/100) (hb : b ≤ b') (ε : ℝ) :
    ¬ Sync.Test (· ≤ ·) G q (W F N A x) k (N^(-a)) (N^b') ε := by
  rintro ⟨s,loop,_,_,⟨_,w⟩|⟨H,c,_,r,_,w⟩⟩
  · have l := Sync.loop_card loop
    obtain ⟨v,p,h,rfl⟩ := loop
    rw [List.toFinset_card_of_nodup h.edges_nodup,Walk.length_edges] at l
    exact no_walk p (by omega) h.edges_nodup hg fun e t =>
      (Real.rpow_le_rpow_of_exponent_le hn hb).trans (w e (List.mem_toFinset.mpr t))
  · have d := good_degree hg H (fun e he =>
      (Real.rpow_le_rpow_of_exponent_le hn (show heavy ≤ -a by unfold heavy; linarith)).trans
        (w e he))
    have u := connected_two H.coe c.coe fun v => le_trans (degree_eq _ _ _ _).le (d v)
    omega

end
end NewtonI.Start
