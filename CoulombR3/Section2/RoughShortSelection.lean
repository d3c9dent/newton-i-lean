import CoulombR3.Section2.RoughMain

open Set

namespace CoulombR3.Section2

/-- Any two distinct pins cannot both be close to the same witness. -/
theorem rough_short_at_most_one_near {ι : Type*} (path : Finset ι)
    (τ : ι → ℝ) {δ t : ℝ} (hδ3 : 2 * δ ^ 3 < δ)
    (hsep : ∀ i ∈ path, ∀ j ∈ path, i ≠ j → δ ≤ |τ i - τ j|)
    {i j : ι} (hi : i ∈ path) (hj : j ∈ path)
    (hti : |τ i - t| ≤ δ ^ 3) (htj : |τ j - t| ≤ δ ^ 3) : i = j := by
  by_contra hne
  have htri : |τ i - τ j| ≤ |τ i - t| + |τ j - t| := by
    rw [show τ i - τ j = (τ i - t) + (t - τ j) by ring, abs_sub_comm (τ j) t]
    exact abs_add_le _ _
  linarith [hsep i hi j hj hne]

/-- Once a branch contains an active edge, its last such edge is terminal
or is immediately followed by the terminal edge. In the latter case
the terminal time is near the witness and separated from the active time. -/
theorem rough_short_last_active {n : ℕ} (τ : Fin n → ℝ) {δ t : ℝ}
    (hδ3 : 2 * δ ^ 3 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ |τ i - τ j|)
    (hex : ∃ i, δ ^ 3 < |τ i - t|) :
    ∃ i : Fin n, δ ^ 3 < |τ i - t| ∧
      (i.val + 1 = n ∨ ∃ j : Fin n, j.val = i.val + 1 ∧ j.val + 1 = n ∧
        |τ j - t| ≤ δ ^ 3 ∧ δ ≤ |τ i - τ j|) := by
  let active := Finset.univ.filter (fun i => δ ^ 3 < |τ i - t|)
  have ha : active.Nonempty := Finset.filter_nonempty_iff.mpr <| by simpa using hex
  let i := active.max' ha
  have hi := (Finset.mem_filter.mp (active.max'_mem ha)).2
  refine ⟨i, hi, ?_⟩
  have hnear (j : Fin n) (hij : i < j) : |τ j - t| ≤ δ ^ 3 := by
    apply le_of_not_gt
    intro hj
    have hmem : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    exact (not_le_of_gt hij) (active.le_max' _ hmem)
  by_cases hN : i.val + 1 = n
  · exact Or.inl hN
  · have hi' := i.isLt
    let j : Fin n := ⟨i.val + 1, by omega⟩
    have hij : i < j := Nat.lt_succ_self _
    have hj := hnear j hij
    have hjN : j.val + 1 = n := by
      have hj' := j.isLt
      by_contra h
      let k : Fin n := ⟨j.val + 1, by omega⟩
      have hjk : j < k := Nat.lt_succ_self _
      have hk := hnear k (hij.trans hjk)
      exact (ne_of_lt hjk) (rough_short_at_most_one_near Finset.univ τ hδ3
        (fun i _ j _ => hsep i j) (Finset.mem_univ j) (Finset.mem_univ k) hj hk)
    exact Or.inr ⟨j, rfl, hjN, hj, hsep i j (ne_of_lt hij)⟩

end CoulombR3.Section2
