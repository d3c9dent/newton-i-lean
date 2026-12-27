import CoulombR3.Section2.Selection
import CoulombR3.Section2.RankProjection
namespace CoulombR3.Section2
universe u v

theorem selectionMass_sum_one {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {G : SimpleGraph V} [DecidableRel G.Adj] (F : Finset (Sym2 V)) (A : G.Subgraph)
    (R : ℕ) (a : ℕ → ℝ) (W : ConnStampedSubgraph G S → ℝ)
    (hZpos : 0 < selectionZ F A R a W) :
    ∑ H : ConnStampedSubgraph G S, selectionMass F A R a W H = 1 := by
    classical
    let Z := selectionZ F A R a W
    have hnum : ∑ H : ConnStampedSubgraph G S,
        (if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G S) ≤ R then
          a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) = Z := by
      unfold Z selectionZ specifiedRankSum
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro H _
      by_cases hA : A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G S) ≤ R
      · simp only [hA, and_self, ↓reduceIte]
        have hmem : stampedRank F (H : StampedSubgraph G S) ∈ Finset.range (R + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hA.2)
        rw [Finset.sum_eq_single (stampedRank F (H : StampedSubgraph G S))]
        · simp
        · intro g _ hne; simp [hne.symm]
        · intro hnot; exact absurd hmem hnot
      · simp only [hA, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro g hg
        have hgR : g ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
        split_ifs with h
        · exfalso; exact hA ⟨h.1, h.2 ▸ hgR⟩
        · simp
    unfold selectionMass
    change (∑ H : ConnStampedSubgraph G S,
      if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G S) ≤ R then
        a (stampedRank F (H : StampedSubgraph G S)) * W H / Z
      else 0) = 1
    have hdiv : ∀ H : ConnStampedSubgraph G S,
        (if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G S) ≤ R then
          a (stampedRank F (H : StampedSubgraph G S)) * W H / Z else 0) =
        (if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G S) ≤ R then
          a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) / Z := fun H => by
      split_ifs <;> simp
    simp_rw [hdiv]
    rw [← Finset.sum_div, hnum, div_self hZpos.ne']

open scoped Classical
theorem rank_cube_uniform (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} {S : Type v} [Fintype V] [Fintype S]
        {G : SimpleGraph V} (F : Finset (Sym2 V))
        (W : ConnStampedSubgraph G S → ℝ), (∀ H, 0 ≤ W H) →
      ∀ (K : ℕ), 1 ≤ K → 5 * K ≤ R →
        ∀ (D lam0 : ℝ), 1 ≤ D → 0 ≤ lam0 →
          SatisfiesExactCover (penalizedWeight (G := G) (S := S) lam0 W) →
          (1 / D ≤ lam0 ∨
            ∀ H : ConnStampedSubgraph G S,
              D < (edgeCount (H : StampedSubgraph G S) : ℝ) → W H = 0) →
          ∀ (N a : ℝ), 1 < N → 0 < a →
          C * Real.log (2+D) ≤ a * Real.log N / ((5*K:ℕ):ℝ)^(1/3:ℝ) →
          (∀ j, K ≤ j → j < 5*K → rankSum F W j ≤ N ^ (-a)) →
          ∀ g, 5*K ≤ g → g ≤ R →
            rankSum F W g ≤ N ^ (-a * ((g:ℝ) / ((5*K:ℕ):ℝ)) ^ (1/3:ℝ)) := by
  obtain ⟨C,η,hC,hη,h⟩ := rank_propagation_uniform.{u,v} R
  refine ⟨C,hC,?_⟩
  intro V S _ _ G F W hw K hk hr D l hd hl hc hcut N a hn ha hsize init g hg hgr
  have hn0 := zero_lt_one.trans hn
  have log := Real.log_pos hn
  have hk0 : (0:ℝ) < K := by exact_mod_cast hk
  let d : ℝ := ((5*K:ℕ):ℝ)^(1/3:ℝ)
  let c := a * Real.log N / d
  have hd0 : 0 < d := by unfold d; positivity
  have hcp : 0 < c := by unfold c; positivity
  let φ (j : ℕ) := c * (j:ℝ)^(1/3:ℝ)
  have pos (j : ℕ) (hj : K ≤ j) : 0 < (j:ℝ)^(1/3:ℝ) := by
    have : 0 < j := by omega
    positivity
  have mono (i j : ℕ) (hij : i ≤ j) : φ i ≤ φ j :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hij) (by norm_num)) hcp.le
  have hp (j : ℕ) (hj : K ≤ j) : 0 < φ j := mul_pos hcp (pos j hj)
  have main := h F W hw K hk hr D l hd hl hc hcut φ (fun j hj _ => hp j hj)
    (fun i j _ hij _ => mono i j hij)
    (fun i j hi hij _ => by
      unfold φ
      rw [mul_div_cancel_right₀ _ (pos j (hi.trans hij)).ne',mul_div_cancel_right₀ _ (pos i hi).ne'])
    (hsize.trans (le_mul_of_one_le_right hcp.le (Real.one_le_rpow (by exact_mod_cast hk) (by norm_num))))
  have hbase : φ (5*K) = a * Real.log N := div_mul_cancel₀ _ hd0.ne'
  rw [Real.rpow_def_of_pos hn0,Real.div_rpow (by positivity) (by positivity)]
  refine (main ?_ g hg hgr).trans (Real.exp_le_exp.mpr ?_)
  · intro j hj hj'
    refine (init j hj hj').trans ?_
    rw [Real.rpow_def_of_pos hn0,Real.exp_le_exp]
    linarith [mono j (5*K) hj'.le]
  · have hpg := hp g (by omega)
    have he : Real.log N * (-a * ((g:ℝ)^(1/3:ℝ) / ((5*K:ℕ):ℝ)^(1/3:ℝ))) = -φ g := by
      unfold φ c d
      ring
    rw [he]
    nlinarith
end CoulombR3.Section2
