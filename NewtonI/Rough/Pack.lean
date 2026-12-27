import CoulombR3.Section2.PackLemma

open Set SimpleGraph CoulombR3.Section2
open scoped Sym2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem count (n M₀ : ℕ) : packK n M₀ =
    1 + 300*n*(1+299^2*M₀)^299 + Nat.choose (6*n) 2 * (1+299^2*M₀)^256 := rfl

lemma band {b : ℕ} (hb : b ∈ packBands) : 2 ≤ b ∧ b ≤ 26 := by
  simp only [packBands,Finset.mem_insert,Finset.mem_singleton] at hb
  omega

/-- §7.2. The argument is independent of the sign of the force. -/
theorem l_pack
    (D : SimpleGraph V) (hD : D.IsTree) (root : V)
    (P : SimpleGraph V) {n M0 : ℕ} (hn : 1 ≤ n)
    (hfan : FanPathBound P M0)
    (chords : Finset (Sym2 V))
    (hchords : ∀ e ∈ chords, IsPresentChord D hD P e)
    (hK : packK n M0 ≤ chords.card) :
    (∃ F : Finset (Sym2 V), F ⊆ chords ∧ F.card = n ∧
      (∀ e ∈ F, chordCycleLen D e ≤ 300) ∧
      (F : Set (Sym2 V)).Pairwise fun e₁ e₂ =>
        Disjoint (chordCycleVerts D hD e₁) (chordCycleVerts D hD e₂)) ∨
    (∃ (I : Finset V) (w : V → V),
      2 * n ≤ I.card ∧
      (∀ z ∈ I, s(z, w z) ∈ chords) ∧
      ((I : Set V).Pairwise fun z₁ z₂ => 64 < D.dist z₁ z₂) ∧
      (∀ z ∈ I, 32 < D.dist z root) ∧
      (∀ z ∈ I, ∀ z' ∈ I, 32 < D.dist (w z) z') ∧
      (let S := insert root (I ∪ I.image w)
       let U := spanTree D hD root S
       letI := Classical.decRel U.Adj
       ∃ I' ⊆ I, n ≤ I'.card ∧ ∀ z ∈ I',
         ∃ hz : z ∈ spanVerts D hD root S,
         ∃ b ∈ packBands,
           1 ≤ (treeLevel U ⟨z, hz⟩ b).card ∧
           (treeLevel U ⟨z, hz⟩ b).card ≤ 5 ∧
           (∀ v, b ≤ U.dist ⟨z, hz⟩ v → U.dist ⟨z, hz⟩ v ≤ b + 4 → U.degree v = 2) ∧
           (∀ v, U.dist ⟨z, hz⟩ v = b →
             ∃ u, U.dist ⟨z, hz⟩ u = b + 4 ∧ ∃ p : U.Walk v u, p.length = 4))) :=
  lemma_2_5_pack D hD root P hn hfan chords hchords hK

end
end NewtonI.Rough

