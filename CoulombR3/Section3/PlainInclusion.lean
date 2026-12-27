import CoulombR3.Section3.PlainEstimate
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}


variable {G' : SimpleGraph I} {J : G.Subgraph} {H : G'.Subgraph}
  {T : StampedSubgraph G (Fin m)} {U : StampedSubgraph G' (Fin m)} {f : V → I}

def Carries (f : V → I) (J : G.Subgraph) (H : G'.Subgraph) :=
  ∀ ⦃x y⦄, J.Adj x y → H.Adj (f x) (f y)

lemma Carries.count (s : Carries f J H) (p : Injective f) (x : V) :
    (subNhd J x).card ≤ (subNhd H (f x)).card := by
  apply Finset.card_le_card_of_injOn f _ (p.injOn)
  intro y m; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s (Finset.mem_filter.mp m).2⟩

lemma Carries.prune (s : Carries f J H) (p : Injective f) :
    Carries f (pruneOnce J) (pruneOnce H) := by
  intro x y h
  exact ⟨⟨H.edge_vert (s h.2.2), h.1.2.trans (s.count p x)⟩,
    ⟨H.edge_vert (s h.2.2).symm,h.2.1.2.trans (s.count p y)⟩,s h.2.2⟩

theorem vertex_le (p : Injective f) (s : Carries f T.sub U.sub)
    (eq : ∀ x y, T.sub.Adj x y → T.stamp s(x,y) = U.stamp s(f x,f y)) (x : V) :
    vertexVariation T x ≤ vertexVariation U (f x) := by
  have h : Carries f (doublePrune T.sub) (doublePrune U.sub) := (s.prune p).prune p
  have c := h.count p x
  by_cases b : (subNhd (doublePrune T.sub) x).card = 2
  · obtain ⟨i,j,ne,a⟩ := Finset.card_eq_two.mp b
    rw [vertexVariation_eq_pair T ne a]
    have w (y : V) (l : y ∈ ({i,j} : Finset V)) :
        f y ∈ subNhd (doublePrune U.sub) (f x) ∧
        normStamp T s(x,y) = normStamp U s(f x,f y) := by
      rw [← a] at l
      have m := (Finset.mem_filter.mp l).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h m⟩, by
        unfold normStamp; rw [eq _ _ ((doublePrune_le T.sub).2 m)]⟩
    obtain ⟨u,z⟩ := w i (by simp)
    obtain ⟨v,y⟩ := w j (by simp)
    rw [z,y]
    by_cases d : (subNhd (doublePrune U.sub) (f x)).card = 2
    · rw [vertexVariation_eq_pair U (p.ne ne) (by
        symm; apply Finset.eq_of_subset_of_card_le (Finset.insert_subset u (Finset.singleton_subset_iff.mpr v))
        rw [d,Finset.card_pair (p.ne ne)])]
    have l : 3 ≤ (subNhd (doublePrune U.sub) (f x)).card := by omega
    rw [vertexVariation,ite_eq_left l]
    have l' : (3:ℝ) ≤ (subNhd (doublePrune U.sub) (f x)).card := by exact_mod_cast l
    exact (abs_sub_le_iff.mpr ⟨by linarith [normStamp_le_one U s(f x,f i),normStamp_nonneg U s(f x,f j)],
      by linarith [normStamp_le_one U s(f x,f j),normStamp_nonneg U s(f x,f i)]⟩)
  by_cases g : 3 ≤ (subNhd (doublePrune T.sub) x).card
  · rw [vertexVariation,vertexVariation,ite_eq_left g,ite_eq_left (g.trans c)]
    gcongr
  rw [vertexVariation,ite_eq_right g,ite_eq_right b]
  exact vertexVariation_nonneg ..

theorem stamp_inclusion (p : Injective f) (s : Carries f T.sub U.sub)
    (eq : ∀ x y, T.sub.Adj x y → T.stamp s(x,y) = U.stamp s(f x,f y)) :
    stampVariation T ≤ stampVariation U := by
  unfold stampVariation
  refine (Finset.sum_le_sum (fun x _ => vertex_le p s eq x)).trans ?_
  rw [← Finset.sum_image p.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => vertexVariation_nonneg ..)
end
end CoulombR3.Section3.FirstEquality
