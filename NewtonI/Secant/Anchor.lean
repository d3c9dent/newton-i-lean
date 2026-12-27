import NewtonI.Secant.Blocks

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2
open Pair
namespace Pulse
variable (P : Pulse) {t u w c : ℝ} {B D : Set ℝ} {k : ℕ}

lemma full_block (h : t ∈ P.slice (k+2)) :
    P.slice (k+1) = Icc ((k:ℝ)*P.ℓ) (((k:ℝ)+1)*P.ℓ) := by
  have hi : ((k:ℝ)+1)*P.ℓ ≤ t := by simpa using h.1.1
  unfold slice blockTrunc blockSet
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  exact inter_eq_left.mpr (Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg k) P.length.le)
    (hi.trans h.2.2))

lemma previous (h : t ∈ P.slice (k+2)) : ∃ u ∈ P.slice (k+1),
    (P.r u)⁻¹ ≤ P.due (P.mass (k+1)) := by
  let a := (k:ℝ)*P.ℓ
  let b := ((k:ℝ)+1)*P.ℓ
  have he : P.slice (k+1) = Icc a b := P.full_block h
  have hb : b-a = P.ℓ := by unfold a b; ring
  have hab := sub_pos.mp (hb.symm ▸ P.length : 0 < b-a)
  have hs : Icc a b ⊆ P.J := he ▸ P.slice_sub (k+1)
  obtain ⟨u,hu,hl⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) (P.ci.mono hs)
  refine ⟨u,he.symm ▸ hu,?_⟩
  have h₁ : (∫ _ in Icc a b, P.i u) ≤ ∫ v in Icc a b, P.i v :=
    setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) (P.interval hs P.ci)
      measurableSet_Icc (fun _ hv => hl hv)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,hb,max_eq_left P.length.le,← he] at h₁
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr P.length).le).trans (P.paid _).2.1
  rw [inv_mul_cancel_left₀ P.length.ne'] at h₂
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ P.nn.le)
  rw [i,m,mul_inv_cancel_left₀ P.nn.ne',inv_pow]

lemma joined (hu : u ∈ P.slice (k+1)) (ht : t ∈ P.slice (k+2)) :
    u ≤ t ∧ Icc u t ⊆ P.slice (k+1) ∪ P.slice (k+2) := by
  have hi : ((k:ℝ)+1)*P.ℓ ≤ t := by simpa using ht.1.1
  have hm := P.full_block ht
  rw [hm] at hu ⊢
  refine ⟨hu.2.trans hi,?_⟩
  intro x hx
  rcases le_total x (((k:ℝ)+1)*P.ℓ) with h|h
  · exact .inl ⟨hu.1.trans hx.1,h⟩
  · exact .inr ⟨⟨by simpa using h,hx.2.trans ht.1.2⟩,
      ⟨(mul_nonneg (Nat.cast_nonneg _) P.length.le).trans (hu.1.trans hx.1),hx.2.trans ht.2.2⟩⟩

lemma budget_joined (hu : u ∈ P.slice (k+1)) (ht : t ∈ P.slice (k+2)) :
    (∫ x in Icc u t, P.W x) ≤ P.Z*P.dual (k+2) := by
  have h := (P.joined hu ht).2
  have hs := Icc_subset_Icc hu.2.1 ht.2.2
  have he : Icc u t \ P.slice (k+1) ⊆ P.slice (k+2) := fun _ hx => (h hx.1).resolve_left hx.2
  rw [← integral_inter_add_sdiff (P.slice_meas (k+1)) (P.interval hs P.cW),dual,mul_add]
  exact add_le_add
    ((P.W_mono inter_subset_right (P.slice_sub _) (P.slice_meas _)).trans (P.paid _).2.2)
    ((P.W_mono he (P.slice_sub _) (P.slice_meas _)).trans (P.paid _).2.2)

def Reach (t w : ℝ) := ∃ u ∈ P.J, u ≤ t ∧ (P.r u)⁻¹ ≤ P.due w ∧
    (∫ x in Icc u t, P.W x) ≤ P.Z*w

lemma whole (ht : t ∈ P.J) : P.Reach t P.raw.mass :=
  ⟨0,P.zero,ht.1,P.initial_inv P.full_paid.1,
    (P.W_mono (Icc_subset_Icc_right ht.2) Subset.rfl measurableSet_Icc).trans P.full_paid.2⟩

lemma block_reach (hk : 1 ≤ k) (ht : t ∈ P.slice k) : P.Reach t (P.dual k) := by
  match k with
  | 0 => omega
  | 1 =>
    have he : P.dual 1 = P.mass 1 := by simp [dual,P.mass_zero]
    rw [he]
    refine ⟨0,P.zero,ht.2.1,P.initial_inv (by simpa using (P.paid 1).1),?_⟩
    apply le_trans _ (P.paid 1).2.2
    apply P.W_mono _ (P.slice_sub _) (P.slice_meas _)
    exact fun _ h => ⟨⟨by simpa using h.1,h.2.trans ht.1.2⟩,h.1,h.2.trans ht.2.2⟩
  | k+2 =>
    obtain ⟨u,hu,hr⟩ := P.previous ht
    exact ⟨u,hu.2,(P.joined hu ht).1,hr.trans (P.due_mono
      (le_add_of_nonneg_right (P.mass_nn _))),P.budget_joined hu ht⟩

end Pulse

end
end NewtonI.Weights
