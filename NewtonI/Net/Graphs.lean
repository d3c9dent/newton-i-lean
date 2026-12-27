import NewtonI.Net.Uniform

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

abbrev Graph (k : ℕ) := Fin k → Fin k → Bool

structure Uniform (K : ℕ) (L M E C : ℝ) : Prop where
  large : 1 ≤ C
  net : ∀ {k : ℕ}, k ≤ K → ∀ (A : Cover.Family), A.D.B.L0 = L → A.M = M → A.D.B.Emax = E →
    3 ≤ (A.n:ℝ) → ∀ (u b d : ℝ), u ∈ A.I → (A.n:ℝ)⁻¹ ≤ b → (A.n:ℝ)⁻¹ ≤ d → d ≤ 1 →
    ∀ (J : ℕ) (P : Selection A k → Prop), (∀ D, P D → Admissible D u b J) →
      Covered P (Real.exp (C*entropy A.n J d)) (Close u (C*d*b) (C*b))

theorem uniform (K : ℕ) (L M E : ℝ) (hl : 0 ≤ L) (hm : 0 < M) (he : 0 ≤ E) :
    ∃ C : ℝ, Uniform K L M E C := by
  choose C hc h using fun k => fixed_graph k L M E hl hm he
  let g := fun k => (Fintype.card (Graph k) : ℝ)
  let D := 1+∑ k ∈ Finset.range (K+1), (g k+C k)
  have hg (k) : 0 ≤ g k := Nat.cast_nonneg _
  have hh (k) (_ : k ∈ Finset.range (K+1)) : 0 ≤ g k+C k :=
    add_nonneg (hg _) (zero_le_one.trans (hc _))
  have hd : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg hh)
  refine ⟨D,hd,?_⟩
  intro k hk A hL hM hE hn u b d hu hb hd' hd₁ J P hP
  have hsum : g k+C k ≤ D := by
    apply (Finset.single_le_sum hh (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
    exact le_add_of_nonneg_left zero_le_one
  have hc' : C k ≤ D := (le_add_of_nonneg_left (hg k)).trans hsum
  have hp : 0 < (A.n:ℝ) := by linarith
  have hp' := (inv_pos.mpr hp).trans_le hd'
  have hx := (one_le_log_of_three_le hn).trans (entropy_large hn hp' J)
  have ha : Covered P ((g k) * Real.exp (C k*entropy A.n J d)) (Close u (C k*d*b) (C k*b)) := by
    apply Covered.indexed (Finset.univ : Finset (Graph k))
      (fun c D => P D ∧ D.keep = c) (fun _ => Real.exp (C k * entropy A.n J d))
    · intro D
      exact ⟨fun hd => ⟨_,Finset.mem_univ _,hd,rfl⟩,fun ⟨_,_,hd,_⟩ => hd⟩
    · intro c _
      exact h k A hL hM hE hn u b d hu hb hd' hd₁ J c _ fun D hD => ⟨hD.2,hP D hD.1⟩
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply ha.mono
  · have h₀ : g k ≤ Real.exp (g k*entropy A.n J d) :=
      (le_mul_of_one_le_right (hg k) hx).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    apply (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le).trans
    rw [← Real.exp_add,← add_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hx))
  · have hbp := ((inv_pos.mpr hp).trans_le hb).le
    exact fun _ _ _ _ h => h.mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hp'.le) hbp)
      (mul_le_mul_of_nonneg_right hc' hbp)

end
end NewtonI.Net
