import CoulombR3.Section3.SeedThreshold
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Reduction Reduction.Blocks

def weak (G : SimpleGraph V) (w : Sym2 V → ℝ) (x : ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ x ≤ w s(u,v)
  symm := ⟨fun _ _ h => ⟨h.1.symm,by rw [Sym2.eq_swap];exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma weak_mem {e : Sym2 V} :
    e ∈ (weak G w x).edgeSet ↔ e ∈ G.edgeSet ∧ x ≤ w e := by
  induction e using Sym2.ind with | _ u v => exact Iff.rfl

lemma connect {u v : V} (small : D ≤ G) (h : FirstEquality.High G D w M) (l : M < x)
    (a : (weak G w x).Reachable u v) :
    (weak D w x).Reachable u v := by
  have t : ∀ᶠ y in 𝓝[<] x, ∀ e, y < w e → x ≤ w e := by
    rw [eventually_all]
    intro e
    by_cases j : x ≤ w e
    · exact Eventually.of_forall fun _ _ => j
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (lt_of_not_ge j))] with y b p
    exact (lt_asymm b p).elim
  obtain ⟨y,m,b,q⟩ := (t.and ((show ∀ᶠ y in 𝓝[<] x, y < x from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds l)))).exists
  have r := reachable_eq_of_le_of_adj_reachable
    (show weak D w x ≤ weak G w x from fun _ _ e => ⟨small e.1,e.2⟩) (by
      intro i j e
      by_cases c : D.Adj i j
      · exact (show (weak D w x).Adj i j from ⟨c,e.2⟩).reachable
      exact (h q e.1 (lt_of_lt_of_le b e.2) c).mono
        (show above D w y ≤ weak D w x from fun _ _ f => ⟨f.1,m _ f.2⟩))
  rwa [r]

lemma one_high (small : D ≤ G) (h : FirstEquality.High G D w M) (l : M < x)
    {e : Sym2 V} (p : e ∈ G.edgeSet) (q : x ≤ w e) :
    ∃ f ∈ D.edgeSet, x ≤ w f := by
  induction e using Sym2.ind with
  | _ u v =>
    have g : (weak G w x).Adj u v := ⟨p,q⟩
    by_contra! no
    have t : ∀ i j, ¬(weak D w x).Adj i j := fun i j m => (no _ m.1).not_ge m.2
    exact t _ _ ((pair_reach (fun i j k a _ => (t i j a).elim)
      (connect small h l g.reachable)).resolve_left g.ne)

lemma another_high (small : D ≤ G) (h : FirstEquality.High G D w M) (l : M < x)
    {e z : Sym2 V} (ne : e ≠ z) (p : e ∈ G.edgeSet) (q : x ≤ w e) :
    ∃ f ∈ D.edgeSet, x ≤ w f ∧ f ≠ z := by
  induction e using Sym2.ind with
  | _ u v =>
    have g : (weak G w x).Adj u v := ⟨p,q⟩
    by_contra! no
    have t : ∀ i j, (weak D w x).Adj i j → s(i,j) = z := fun _ _ m => no _ m.1 m.2
    have a : Matching (weak D w x) := fun i j k a b => by
      simpa [b.ne] using (t i j a).trans (t i k b).symm
    exact ne (t _ _ ((pair_reach a (connect small h l g.reachable)).resolve_left g.ne))

end
end CoulombR3.Section3.Specification
