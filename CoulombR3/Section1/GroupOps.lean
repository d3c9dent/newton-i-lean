import CoulombR3.Section1.Defs

/-!
# Operations on finite groups

This file provides an operation for adjoining one extra, noninteracting singleton class to a
`GroupSystem`.  It is used in Section 1.3 to apply the occupation-time estimate to a probe
group together with one independent characteristic.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1
namespace GroupSystem

variable {k : ℕ} (S : GroupSystem k)

/-- Adjoin one extra singleton class with prescribed path data.  The new label does not interact
with the old labels, so its equation of motion is simply `u' = F + B`. -/
noncomputable def appendSingleton
    (y v u g F B : ℝ → R3)
    (hy_cont : ContinuousOn y S.J)
    (hv_cont : ContinuousOn v S.J)
    (hv_eq : ∀ t ∈ S.J, v t = u t + g t)
    (hy_int : ∀ a ∈ S.J, ∀ b ∈ S.J, y b - y a = ∫ t in a..b, v t)
    (hu_int : ∀ a ∈ S.J, ∀ b ∈ S.J, u b - u a = ∫ t in a..b, (F t + B t))
    (hF_int : IntervalIntegrable F volume S.t₀ S.t₁)
    (hB_int : IntervalIntegrable B volume S.t₀ S.t₁)
    (hF_lip : ∀ i, ∀ t ∈ S.J, ‖S.F i t - F t‖ ≤ S.L₀ * ‖S.x i t - y t‖) :
    GroupSystem (k + 1) := by
  classical
  have hy_cont' : ContinuousOn y (Icc S.t₀ S.t₁) := by
    simpa only [GroupSystem.J] using hy_cont
  have hv_cont' : ContinuousOn v (Icc S.t₀ S.t₁) := by
    simpa only [GroupSystem.J] using hv_cont
  have hv_eq' : ∀ t ∈ Icc S.t₀ S.t₁, v t = u t + g t := by
    simpa only [GroupSystem.J] using hv_eq
  have hy_int' : ∀ a ∈ Icc S.t₀ S.t₁, ∀ b ∈ Icc S.t₀ S.t₁,
      y b - y a = ∫ t in a..b, v t := by
    simpa only [GroupSystem.J] using hy_int
  have hu_int' : ∀ a ∈ Icc S.t₀ S.t₁, ∀ b ∈ Icc S.t₀ S.t₁,
      u b - u a = ∫ t in a..b, (F t + B t) := by
    simpa only [GroupSystem.J] using hu_int
  have hF_lip' : ∀ i, ∀ t ∈ Icc S.t₀ S.t₁,
      ‖S.F i t - F t‖ ≤ S.L₀ * ‖S.x i t - y t‖ := by
    simpa only [GroupSystem.J] using hF_lip
  let cnew : ℕ := (∑ i : Fin k, S.cls i) + 1
  have hcls_lt : ∀ i : Fin k, S.cls i < cnew := by
    intro i
    have hle : S.cls i ≤ ∑ j : Fin k, S.cls j :=
      Finset.single_le_sum (f := S.cls) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let cls' : Fin (k + 1) → ℕ := Fin.snoc (fun i => S.cls i) cnew
  let x' : Fin (k + 1) → ℝ → R3 := Fin.snoc (fun i => S.x i) y
  let v' : Fin (k + 1) → ℝ → R3 := Fin.snoc (fun i => S.v i) v
  let u' : Fin (k + 1) → ℝ → R3 := Fin.snoc (fun i => S.u i) u
  let g' : Fin (k + 1) → ℝ → R3 := Fin.snoc (fun i => S.g i) g
  let F' : Fin (k + 1) → ℝ → R3 := Fin.snoc (fun i => S.F i) F
  let B' : Fin (k + 1) → ℝ → R3 := Fin.snoc (fun i => S.B i) B
  have hcls_old : ∀ i : Fin k, cls' i.castSucc = S.cls i := by
    intro i; simp [cls', Fin.snoc_castSucc]
  have hcls_new : cls' (Fin.last k) = cnew := by
    simp [cls', Fin.snoc_last]
  have hx_old : ∀ i : Fin k, x' i.castSucc = S.x i := by
    intro i; simp [x', Fin.snoc_castSucc]
  have hx_new : x' (Fin.last k) = y := by simp [x', Fin.snoc_last]
  have hv_old : ∀ i : Fin k, v' i.castSucc = S.v i := by
    intro i; simp [v', Fin.snoc_castSucc]
  have hv_new : v' (Fin.last k) = v := by simp [v', Fin.snoc_last]
  have hu_old : ∀ i : Fin k, u' i.castSucc = S.u i := by
    intro i; simp [u', Fin.snoc_castSucc]
  have hu_new : u' (Fin.last k) = u := by simp [u', Fin.snoc_last]
  have hg_old : ∀ i : Fin k, g' i.castSucc = S.g i := by
    intro i; simp [g', Fin.snoc_castSucc]
  have hg_new : g' (Fin.last k) = g := by simp [g', Fin.snoc_last]
  have hF_old : ∀ i : Fin k, F' i.castSucc = S.F i := by
    intro i; simp [F', Fin.snoc_castSucc]
  have hF_new : F' (Fin.last k) = F := by simp [F', Fin.snoc_last]
  have hB_old : ∀ i : Fin k, B' i.castSucc = S.B i := by
    intro i; simp [B', Fin.snoc_castSucc]
  have hB_new : B' (Fin.last k) = B := by simp [B', Fin.snoc_last]
  have hpartners_old : ∀ i : Fin k,
      (Finset.univ.filter (fun j : Fin (k + 1) => cls' i.castSucc = cls' j ∧ i.castSucc ≠ j))
        = (S.partners i).map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
    intro i
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hj
      rcases hj with ⟨hclsj, hne⟩
      cases j using Fin.lastCases with
      | last =>
        exfalso
        have hcs : S.cls i = cnew := by
          simpa [hcls_old, hcls_new] using hclsj
        exact (Nat.ne_of_lt (hcls_lt i)) hcs
      | cast j' =>
        refine ⟨j', ?_, by simp⟩
        exact (S.mem_partners).2 ⟨by simpa [hcls_old] using hclsj,
          by simpa using hne⟩
    · rintro ⟨j', hj', rfl⟩
      have h' := (S.mem_partners).mp hj'
      exact ⟨by simpa [hcls_old] using h'.1, by simpa using h'.2⟩
  have hpartners_new : (Finset.univ.filter
      (fun j : Fin (k + 1) => cls' (Fin.last k) = cls' j ∧ Fin.last k ≠ j)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨hclsj, hne⟩
    cases j using Fin.lastCases with
    | last => exact hne rfl
    | cast j' =>
      have hcs : cnew = S.cls j' := by
        simpa [hcls_new, hcls_old] using hclsj
      exact (Nat.ne_of_gt (hcls_lt j')) hcs
  refine
    { t₀ := S.t₀
      t₁ := S.t₁
      ht := S.ht
      N := S.N
      hN := S.hN
      L₀ := S.L₀
      hL₀ := S.hL₀
      cls := cls'
      x := x'
      v := v'
      u := u'
      g := g'
      F := F'
      B := B'
      hx_cont := ?_
      hv_cont := ?_
      hx_int := ?_
      hv_eq := ?_
      hsep := ?_
      hF_int := ?_
      hB_int := ?_
      hF_lip := ?_
      hu_int := ?_ }
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [x', Fin.snoc_last] using hy_cont'
    | cast i => simpa [x', Fin.snoc_castSucc] using S.hx_cont i
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [v', Fin.snoc_last] using hv_cont'
    | cast i => simpa [v', Fin.snoc_castSucc] using S.hv_cont i
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [x', v', Fin.snoc_last] using hy_int'
    | cast i => simpa [x', v', Fin.snoc_castSucc] using S.hx_int i
  · intro i t ht
    cases i using Fin.lastCases with
    | last => simpa [v', u', g', Fin.snoc_last] using hv_eq' t ht
    | cast i => simpa [v', u', g', Fin.snoc_castSucc] using S.hv_eq i t ht
  · intro i j hcl hij t ht
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j' =>
        exfalso
        have hcs : cnew = S.cls j' := by
          simpa [hcls_new, hcls_old] using hcl
        exact (Nat.ne_of_gt (hcls_lt j')) hcs
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        exfalso
        have hcs : S.cls i' = cnew := by
          simpa [hcls_old, hcls_new] using hcl
        exact (Nat.ne_of_lt (hcls_lt i')) hcs
      | cast j' =>
        have hcl' : S.cls i' = S.cls j' := by
          simpa [hcls_old] using hcl
        have hij' : i' ≠ j' := by
          intro h; apply hij; simp [h]
        simpa [x', Fin.snoc_castSucc] using S.hsep i' j' hcl' hij' t ht
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [F', Fin.snoc_last] using hF_int
    | cast i => simpa [F', Fin.snoc_castSucc] using S.hF_int i
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [B', Fin.snoc_last] using hB_int
    | cast i => simpa [B', Fin.snoc_castSucc] using S.hB_int i
  · intro i j t ht
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => simp [F', x', Fin.snoc_last]
      | cast j' =>
        simpa [F', x', Fin.snoc_last, Fin.snoc_castSucc, norm_sub_rev] using hF_lip' j' t ht
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        simpa [F', x', Fin.snoc_last, Fin.snoc_castSucc] using hF_lip' i' t ht
      | cast j' =>
        simpa [F', x', Fin.snoc_castSucc] using S.hF_lip i' j' t ht
  · intro i a ha b hb
    cases i using Fin.lastCases with
    | last =>
      have hui := hu_int' a ha b hb
      have hfun : ∀ t : ℝ,
          (S.N⁻¹ • (∑ j ∈ (Finset.univ.filter
            (fun j : Fin (k + 1) => cls' (Fin.last k) = cls' j ∧ Fin.last k ≠ j)),
              coulombK (x' (Fin.last k) t - x' j t))) +
              F' (Fin.last k) t + B' (Fin.last k) t = F t + B t := by
        intro t
        rw [hpartners_new]
        simp [F', B', Fin.snoc_last]
      rw [hu_new, hui]
      apply intervalIntegral.integral_congr
      intro t ht
      exact (hfun t).symm
    | cast i' =>
      have hui := S.hu_int i' a ha b hb
      have hpart := hpartners_old i'
      have hfun : ∀ t : ℝ,
          (S.N⁻¹ • (∑ j ∈ (Finset.univ.filter
            (fun j : Fin (k + 1) => cls' i'.castSucc = cls' j ∧ i'.castSucc ≠ j)),
              coulombK (x' i'.castSucc t - x' j t))) +
              F' i'.castSucc t + B' i'.castSucc t =
          (S.N⁻¹ • (∑ j ∈ S.partners i', coulombK (S.x i' t - S.x j t))) +
              S.F i' t + S.B i' t := by
        intro t
        rw [hpart]
        simp [Finset.smul_sum, hx_old, hF_old, hB_old]
      rw [hu_old, hui]
      apply intervalIntegral.integral_congr
      intro t ht
      exact (hfun t).symm

end GroupSystem
end Section1
end CoulombR3
