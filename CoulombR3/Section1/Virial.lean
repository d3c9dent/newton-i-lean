import Mathlib
import CoulombR3.Section1.Defs
import CoulombR3.Section1.Calculus

/-!
# Section 1.1 (Step 3): Virial and Relative-Energy Estimates

Formalization of Step 3 (`eq:TVu`) of Section 1.1 of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*,
exported cleanly for reuse in Section 1.2 (`s:weights`).

Main results:
- `virial_A_bound`: `A ≤ k² (Y + Φ + N g⁴ |J|)`
- `uDiff_variation_bound`: `∫_J ‖u_i' - u_j'‖ ≤ 2 A + Φ`
- `H_osc_bound`: `|H(b) - H(a)| ≤ k Y Φ + 2 g A`
- `potDeriv_integral_bound`: `∫_J |(S₁/N)'| ≤ 2 U A`
- `norm_u_sub_sq_le_four_H`: `‖u_i - u_j‖² ≤ 4 H`
- `S_nu_one_sq_le_S_nu_two`: `(S₁)² ≤ k² S₂`
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

lemma continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have h3 : ContinuousOn (fun x => f a x + ∑ i ∈ s, f i x) t := h1.add h2
    simpa only [Finset.sum_insert ha] using h3

lemma intervalIntegrable_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | insert c s hc ih =>
    have h1 := hf c (Finset.mem_insert_self c s)
    have h2 := ih fun d hd => hf d (Finset.mem_insert_of_mem hd)
    have h3 : IntervalIntegrable (fun x => f c x + ∑ i ∈ s, f i x) volume a b := h1.add h2
    simpa only [Finset.sum_insert hc] using h3

private lemma intervalIntegrable_finset_sum_r3 {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → R3} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | insert c s hc ih =>
    have h1 := hf c (Finset.mem_insert_self c s)
    have h2 := ih fun d hd => hf d (Finset.mem_insert_of_mem hd)
    have h3 : IntervalIntegrable (fun x => f c x + ∑ i ∈ s, f i x) volume a b := h1.add h2
    simpa only [Finset.sum_insert hc] using h3

lemma integral_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have h1 := hf c (Finset.mem_insert_self c s)
    have h2 : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b :=
      intervalIntegrable_finset_sum_real s fun d hd => hf d (Finset.mem_insert_of_mem hd)
    simp_rw [Finset.sum_insert hc]
    rw [intervalIntegral.integral_add h1 h2, ih fun d hd => hf d (Finset.mem_insert_of_mem hd)]

private lemma integral_finset_sum_r3 {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → R3} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have h1 := hf c (Finset.mem_insert_self c s)
    have h2 : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b :=
      intervalIntegrable_finset_sum_r3 s fun d hd => hf d (Finset.mem_insert_of_mem hd)
    simp_rw [Finset.sum_insert hc]
    rw [intervalIntegral.integral_add h1 h2, ih fun d hd => hf d (Finset.mem_insert_of_mem hd)]

namespace GroupSystem

variable {k : ℕ} (S : GroupSystem k)

/-- Ordered interacting pairs `{(i, j) | i ~ j}`. -/
def simPairs : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun p => S.sim p.1 p.2)

lemma mem_simPairs {p : Fin k × Fin k} : p ∈ S.simPairs ↔ S.sim p.1 p.2 := by
  simp [simPairs]

lemma sim_symm {i j : Fin k} (h : S.sim i j) : S.sim j i :=
  ⟨h.1.symm, h.2.symm⟩

lemma card_simPairs_le : (S.simPairs.card : ℝ) ≤ (k : ℝ) ^ 2 := by
  have h1 : S.simPairs.card ≤ Fintype.card (Fin k × Fin k) := Finset.card_le_univ _
  have h2 : Fintype.card (Fin k × Fin k) = k * k := by simp
  have h3 : (S.simPairs.card : ℝ) ≤ (k * k : ℕ) := by exact_mod_cast (h2 ▸ h1)
  simpa [sq] using h3

/-- `S_ν(t) = ∑_{{i,j}: i ~ j} r_{ij}(t)^{-ν} = (1/2) ∑_{i ~ j} r_{ij}(t)^{-ν}`. -/
noncomputable def S_nu (ν : ℕ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ S.simPairs, (S.r p.1 p.2 t ^ ν)⁻¹

/-- `A = N⁻¹ ∫_J S_2(t) dt`. -/
noncomputable def A_val : ℝ :=
  S.N⁻¹ * ∫ t in S.t₀..S.t₁, S.S_nu 2 t

/-- Unit separation vector `n_{ij}(t) = (x_i(t) - x_j(t)) / r_{ij}(t)`. -/
noncomputable def nVec (i j : Fin k) (t : ℝ) : R3 :=
  (S.r i j t)⁻¹ • (S.x i t - S.x j t)

/-- Virial functional `P(t) = (1/2) ∑_{i ~ j} ⟨n_{ij}(t), u_i(t) - u_j(t)⟩`. -/
noncomputable def P_val (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ S.simPairs, inner ℝ (S.nVec p.1 p.2 t) (S.u p.1 t - S.u p.2 t)

/-- Mean corrected velocity `ū(t) = k⁻¹ ∑_i u_i(t)`. -/
noncomputable def uMean (t : ℝ) : R3 :=
  (k : ℝ)⁻¹ • ∑ i : Fin k, S.u i t

/-- Relative energy `H(t) = (1/2) ∑_i ‖u_i(t) - ū(t)‖² + N⁻¹ S_1(t)`. -/
noncomputable def H_val (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin k, ‖S.u i t - S.uMean t‖ ^ 2) + S.N⁻¹ * S.S_nu 1 t

/-- Internal Coulomb force on particle `i`: `N⁻¹ ∑_{j ~ i} K(x_i - x_j)`. -/
noncomputable def coulombForce (i : Fin k) (t : ℝ) : R3 :=
  S.N⁻¹ • ∑ j ∈ S.partners i, coulombK (S.x i t - S.x j t)

/-- Time derivative of the potential energy `N⁻¹ S_1(t)`. -/
noncomputable def potDeriv (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * S.N⁻¹ *
    ∑ p ∈ S.simPairs, inner ℝ (S.v p.1 t - S.v p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))

lemma hv_intervalIntegrable (i : Fin k) {a b : ℝ} (hab : a ≤ b) (ha : a ∈ S.J) (hb : b ∈ S.J) :
    IntervalIntegrable (S.v i) volume a b :=
  ((S.hv_cont i).mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab

lemma hx_sub_int (i j : Fin k) {a b : ℝ} (hab : a ≤ b) (ha : a ∈ S.J) (hb : b ∈ S.J) :
    (S.x i b - S.x j b) - (S.x i a - S.x j a) = ∫ s in a..b, (S.v i s - S.v j s) := by
  rw [intervalIntegral.integral_sub (S.hv_intervalIntegrable i hab ha hb)
      (S.hv_intervalIntegrable j hab ha hb),
    ← S.hx_int i a ha b hb, ← S.hx_int j a ha b hb]
  abel

lemma hu_sub_int (i j : Fin k) {a b : ℝ} (hab : a ≤ b) (ha : a ∈ S.J) (hb : b ∈ S.J) :
    (S.u i b - S.u j b) - (S.u i a - S.u j a) = ∫ s in a..b, (S.uDeriv i s - S.uDeriv j s) := by
  have hint1 : IntervalIntegrable (S.uDeriv i) volume a b :=
    (S.uDeriv_intervalIntegrable i).mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le S.ht]; exact Icc_subset_Icc ha.1 hb.2)
  have hint2 : IntervalIntegrable (S.uDeriv j) volume a b :=
    (S.uDeriv_intervalIntegrable j).mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le S.ht]; exact Icc_subset_Icc ha.1 hb.2)
  have h1 : S.u i b - S.u i a = ∫ s in a..b, S.uDeriv i s := S.hu_int i a ha b hb
  have h2 : S.u j b - S.u j a = ∫ s in a..b, S.uDeriv j s := S.hu_int j a ha b hb
  rw [intervalIntegral.integral_sub hint1 hint2, ← h1, ← h2]
  abel

lemma S_nu_nonneg (ν : ℕ) (t : ℝ) : 0 ≤ S.S_nu ν t := by
  unfold S_nu
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => ?_)
  exact inv_nonneg.mpr (pow_nonneg (norm_nonneg _) ν)

lemma S_nu_continuousOn (ν : ℕ) : ContinuousOn (S.S_nu ν) S.J := by
  unfold S_nu
  refine continuousOn_const.mul ?_
  refine continuousOn_finset_sum_real S.simPairs fun p hp => ?_
  have hsim := S.mem_simPairs.mp hp
  have hsub : ContinuousOn (fun t => S.x p.1 t - S.x p.2 t) S.J :=
    (S.hx_cont p.1).sub (S.hx_cont p.2)
  exact (hsub.norm.pow ν).inv₀ fun t ht =>
    pow_ne_zero ν (ne_of_gt (S.hsep p.1 p.2 hsim.1 hsim.2 t ht))

lemma S_nu_intervalIntegrable (ν : ℕ) : IntervalIntegrable (S.S_nu ν) volume S.t₀ S.t₁ :=
  (S.S_nu_continuousOn ν).intervalIntegrable_of_Icc S.ht

lemma A_val_nonneg : 0 ≤ S.A_val := by
  unfold A_val
  refine mul_nonneg (inv_nonneg.mpr S.hN.le) ?_
  exact intervalIntegral.integral_nonneg S.ht fun t _ => S.S_nu_nonneg 2 t

lemma norm_nVec {i j : Fin k} (h : S.sim i j) {t : ℝ} (ht : t ∈ S.J) :
    ‖S.nVec i j t‖ = 1 := by
  have hpos : 0 < ‖S.x i t - S.x j t‖ := S.hsep i j h.1 h.2 t ht
  unfold nVec r
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

lemma potDeriv_continuousOn : ContinuousOn S.potDeriv S.J := by
  unfold potDeriv
  refine continuousOn_const.mul ?_
  refine continuousOn_finset_sum_real S.simPairs fun p hp => ?_
  exact ((S.hv_cont p.1).sub (S.hv_cont p.2)).inner
    (S.coulombK_continuousOn (S.mem_simPairs.mp hp))

/-! ### Convexity / monotonicity of the Euclidean norm gradient -/

/-- Monotonicity of `x ↦ x / ‖x‖ = ∇‖x‖`: `⟨a/‖a‖ - b/‖b‖, a - b⟩ ≥ 0`. -/
lemma norm_grad_monotone (a b : R3) (ha : 0 < ‖a‖) (hb : 0 < ‖b‖) :
    0 ≤ inner ℝ (‖a‖⁻¹ • a - ‖b‖⁻¹ • b) (a - b) := by
  have hcs : inner ℝ a b ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hexp :
      inner ℝ (‖a‖⁻¹ • a - ‖b‖⁻¹ • b) (a - b) =
        (‖a‖ + ‖b‖) * (1 - inner ℝ a b / (‖a‖ * ‖b‖)) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b a]
    field_simp [ne_of_gt ha, ne_of_gt hb]
    ring
  rw [hexp]
  refine mul_nonneg (by linarith) ?_
  have h1 : inner ℝ a b / (‖a‖ * ‖b‖) ≤ 1 := (div_le_one (mul_pos ha hb)).mpr hcs
  linarith

/-- Total Coulomb force contribution to `P'` is at least `2 N⁻¹ S_2`. -/
lemma coulomb_virial_lower {t : ℝ} (ht : t ∈ S.J) :
    2 * S.N⁻¹ * S.S_nu 2 t ≤
      (1 / 2 : ℝ) * ∑ p ∈ S.simPairs,
        inner ℝ (S.nVec p.1 p.2 t) (S.coulombForce p.1 t - S.coulombForce p.2 t) := by
  have hsym :
      (1 / 2 : ℝ) * ∑ p ∈ S.simPairs,
        inner ℝ (S.nVec p.1 p.2 t) (S.coulombForce p.1 t - S.coulombForce p.2 t) =
      ∑ p ∈ S.simPairs, inner ℝ (S.nVec p.1 p.2 t) (S.coulombForce p.1 t) := by
    have hswap :
        ∑ p ∈ S.simPairs, inner ℝ (S.nVec p.1 p.2 t) (S.coulombForce p.2 t) =
        -∑ p ∈ S.simPairs, inner ℝ (S.nVec p.1 p.2 t) (S.coulombForce p.1 t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; exact S.mem_simPairs.mpr (S.sim_symm (S.mem_simPairs.mp hp))
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        exact ⟨(p.2, p.1), S.mem_simPairs.mpr (S.sim_symm (S.mem_simPairs.mp hp)), by simp⟩
      · intro p _
        have hn : S.nVec p.2 p.1 t = -S.nVec p.1 p.2 t := by
          unfold nVec r
          rw [norm_sub_rev, show S.x p.2 t - S.x p.1 t = -(S.x p.1 t - S.x p.2 t) by abel, smul_neg]
        dsimp only
        rw [hn, inner_neg_left, neg_neg]
    simp_rw [inner_sub_right]
    rw [Finset.sum_sub_distrib, hswap]
    ring
  rw [hsym]
  have hexpand :
      ∑ p ∈ S.simPairs, inner ℝ (S.nVec p.1 p.2 t) (S.coulombForce p.1 t) =
      S.N⁻¹ * ∑ p ∈ S.simPairs, ∑ l ∈ S.partners p.1,
        inner ℝ (S.nVec p.1 p.2 t) (coulombK (S.x p.1 t - S.x l t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [coulombForce, real_inner_smul_right, inner_sum]
  rw [hexpand]
  have hsplit :
      ∑ p ∈ S.simPairs, ∑ l ∈ S.partners p.1,
        inner ℝ (S.nVec p.1 p.2 t) (coulombK (S.x p.1 t - S.x l t)) =
      (∑ p ∈ S.simPairs, (S.r p.1 p.2 t ^ 2)⁻¹) +
      ∑ p ∈ S.simPairs, ∑ l ∈ (S.partners p.1).erase p.2,
        inner ℝ (S.nVec p.1 p.2 t) (coulombK (S.x p.1 t - S.x l t)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmem : p.2 ∈ S.partners p.1 := S.mem_partners.mpr (S.mem_simPairs.mp hp)
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    have hpos : 0 < S.r p.1 p.2 t := S.hsep p.1 p.2 (S.mem_simPairs.mp hp).1 (S.mem_simPairs.mp hp).2 t ht
    simp only [nVec, real_inner_smul_left, inner_coulombK_self, r]
    field_simp [ne_of_gt hpos]
  rw [hsplit]
  let T : Finset (Fin k × Fin k × Fin k) :=
    Finset.univ.filter fun q => S.sim q.1 q.2.1 ∧ S.sim q.1 q.2.2 ∧ q.2.2 ≠ q.2.1
  have htriple_eq :
      ∑ p ∈ S.simPairs, ∑ l ∈ (S.partners p.1).erase p.2,
        inner ℝ (S.nVec p.1 p.2 t) (coulombK (S.x p.1 t - S.x l t)) =
      ∑ q ∈ T, inner ℝ (S.nVec q.1 q.2.1 t) (coulombK (S.x q.1 t - S.x q.2.2 t)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s => (s.1.1, s.1.2, s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, S.mem_simPairs, Finset.mem_erase, S.mem_partners] at hs
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hs.1, hs.2.2, hs.2.1⟩
    · intro s₁ _ s₂ _ h
      rcases s₁ with ⟨⟨i₁, j₁⟩, l₁⟩; rcases s₂ with ⟨⟨i₂, j₂⟩, l₂⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · intro q hq
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨⟨(q.1, q.2.1), q.2.2⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, S.mem_simPairs, Finset.mem_erase, S.mem_partners]
      exact ⟨hq.1, hq.2.2, hq.2.1⟩
    · intro s _; rfl
  have htriple_nonneg :
      0 ≤ ∑ q ∈ T, inner ℝ (S.nVec q.1 q.2.1 t) (coulombK (S.x q.1 t - S.x q.2.2 t)) := by
    have hswap :
        ∑ q ∈ T, inner ℝ (S.nVec q.1 q.2.1 t) (coulombK (S.x q.1 t - S.x q.2.2 t)) =
        ∑ q ∈ T, inner ℝ (-S.nVec q.2.2 q.2.1 t) (coulombK (S.x q.1 t - S.x q.2.2 t)) := by
      refine Finset.sum_nbij (fun q => (q.2.2, q.2.1, q.1)) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨⟨hq.2.1.1.symm.trans hq.1.1, hq.2.2⟩, S.sim_symm hq.2.1, hq.1.2⟩
      · intro q₁ _ q₂ _ h
        rcases q₁ with ⟨i₁, j₁, l₁⟩; rcases q₂ with ⟨i₂, j₂, l₂⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · intro q hq
        simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(q.2.2, q.2.1, q.1), ?_, by simp⟩
        simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hq.2.1.1.symm.trans hq.1.1, hq.2.2⟩, S.sim_symm hq.2.1, hq.1.2⟩
      · intro q _
        dsimp only
        have hneg : S.x q.2.2 t - S.x q.1 t = -(S.x q.1 t - S.x q.2.2 t) := by abel
        rw [hneg, coulombK_neg, inner_neg_right, inner_neg_left, neg_neg]
    have h2sum :
        2 * ∑ q ∈ T, inner ℝ (S.nVec q.1 q.2.1 t) (coulombK (S.x q.1 t - S.x q.2.2 t)) =
        ∑ q ∈ T, inner ℝ (S.nVec q.1 q.2.1 t - S.nVec q.2.2 q.2.1 t)
          (coulombK (S.x q.1 t - S.x q.2.2 t)) := by
      conv_lhs => rw [two_mul]
      conv_lhs => arg 2; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← inner_add_left, ← sub_eq_add_neg]
    have hnonneg2 : 0 ≤ 2 * ∑ q ∈ T, inner ℝ (S.nVec q.1 q.2.1 t) (coulombK (S.x q.1 t - S.x q.2.2 t)) := by
      rw [h2sum]
      refine Finset.sum_nonneg fun q hq => ?_
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have ha : 0 < ‖S.x q.1 t - S.x q.2.1 t‖ := S.hsep q.1 q.2.1 hq.1.1 hq.1.2 t ht
      have hb : 0 < ‖S.x q.2.2 t - S.x q.2.1 t‖ :=
        S.hsep q.2.2 q.2.1 (hq.2.1.1.symm.trans hq.1.1) hq.2.2 t ht
      have hdiff : S.x q.1 t - S.x q.2.2 t = (S.x q.1 t - S.x q.2.1 t) - (S.x q.2.2 t - S.x q.2.1 t) := by
        abel
      unfold coulombK
      rw [real_inner_smul_right]
      refine mul_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3)) ?_
      rw [hdiff]
      exact norm_grad_monotone (S.x q.1 t - S.x q.2.1 t) (S.x q.2.2 t - S.x q.2.1 t) ha hb
    linarith
  rw [htriple_eq]
  have hS2 : 2 * S.N⁻¹ * S.S_nu 2 t = S.N⁻¹ * ∑ p ∈ S.simPairs, (S.r p.1 p.2 t ^ 2)⁻¹ := by
    unfold S_nu; ring
  rw [hS2]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htriple_nonneg) (inv_nonneg.mpr S.hN.le)

/-- Pointwise lower bound on `⟨n', u⟩` in Step 3:
`⟨r⁻¹ (v - ⟨v, n⟩ n), u⟩ ≥ -(N⁻¹ r⁻² + N g⁴ / 4)` whenever `v = u + g`, `‖g‖ ≤ 2 g_bound`. -/
lemma unit_vec_deriv_inner_lower {r N g_bound : ℝ} (hr : 0 < r) (hN : 0 < N)
    {n u g : R3} (hn : ‖n‖ = 1) (hg : ‖g‖ ≤ 2 * g_bound) :
    -(N⁻¹ * (r ^ 2)⁻¹ + N * g_bound ^ 4 / 4) ≤
      inner ℝ (r⁻¹ • ((u + g) - inner ℝ (u + g) n • n)) u := by
  let w : R3 := u - inner ℝ u n • n
  let e : R3 := g - inner ℝ g n • n
  have hwe : (u + g) - inner ℝ (u + g) n • n = w + e := by
    simp only [w, e, inner_add_left, add_smul]
    abel
  have hwn : inner ℝ w n = 0 := by
    simp [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  have hen : inner ℝ e n = 0 := by
    simp [e, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  have hinner_u : inner ℝ (w + e) u = inner ℝ (w + e) w := by
    have hu : u = w + inner ℝ u n • n := by simp [w]
    conv_lhs => rw [hu]
    rw [inner_add_right, real_inner_smul_right, inner_add_left (x := w) (y := e) (z := n), hwn, hen]
    ring
  have hsq : inner ℝ (w + e) w = ‖w + (1 / 2 : ℝ) • e‖ ^ 2 - ‖e‖ ^ 2 / 4 := by
    rw [← real_inner_self_eq_norm_sq (w + (1 / 2 : ℝ) • e), ← real_inner_self_eq_norm_sq e]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm e w]
    ring
  have he_norm : ‖e‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    have hpyth : ‖g‖ ^ 2 = ‖e‖ ^ 2 + (inner ℝ g n) ^ 2 := by
      have hg_eq : g = e + inner ℝ g n • n := by simp [e]
      have hne : inner ℝ n e = 0 := by rw [real_inner_comm, hen]
      conv_lhs => rw [hg_eq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hen, hne, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
      ring
    nlinarith [sq_nonneg (inner ℝ g n)]
  have he_bound : ‖e‖ ^ 2 / 4 ≤ g_bound ^ 2 := by
    have h1 : ‖g‖ ^ 2 ≤ (2 * g_bound) ^ 2 := by
      have hg_nonneg : 0 ≤ 2 * g_bound := le_trans (norm_nonneg g) hg
      nlinarith [norm_nonneg g]
    nlinarith
  have hamgm : g_bound ^ 2 / r ≤ N⁻¹ * (r ^ 2)⁻¹ + N * g_bound ^ 4 / 4 := by
    have hsq0 : 0 ≤ (1 / (Real.sqrt N * r) - Real.sqrt N * g_bound ^ 2 / 2) ^ 2 := sq_nonneg _
    have hsqrt : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
    have hsqrt_ne : Real.sqrt N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN)
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hcalc : (1 / (Real.sqrt N * r) - Real.sqrt N * g_bound ^ 2 / 2) ^ 2 =
        (Real.sqrt N ^ 2)⁻¹ * (r ^ 2)⁻¹ + Real.sqrt N ^ 2 * g_bound ^ 4 / 4 - g_bound ^ 2 / r := by
      field_simp [hsqrt_ne, hr_ne]
      ring
    rw [hsqrt] at hcalc
    linarith
  rw [hwe, real_inner_smul_left, hinner_u, hsq]
  have h1 : -‖e‖ ^ 2 / 4 ≤ ‖w + (1 / 2 : ℝ) • e‖ ^ 2 - ‖e‖ ^ 2 / 4 := by
    nlinarith [sq_nonneg ‖w + (1 / 2 : ℝ) • e‖]
  have h2 : -(g_bound ^ 2 / r) ≤ r⁻¹ * (‖w + (1 / 2 : ℝ) • e‖ ^ 2 - ‖e‖ ^ 2 / 4) := by
    have : -(g_bound ^ 2 / r) = r⁻¹ * (-g_bound ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr.le)
  linarith

/-! ### Step 3 main bounds (`eq:TVu`) -/

/-- Virial bound on `A = N⁻¹ ∫_J S_2 dt`:
`A ≤ k² (Y + Φ + N g⁴ |J|)`. -/
theorem virial_A_bound {Y g_bound : ℝ} (hY_nonneg : 0 ≤ Y) (hg_nonneg : 0 ≤ g_bound)
    (hY : ∀ i j, ∀ t ∈ S.J, ‖S.u i t - S.u j t‖ ≤ Y)
    (hg : ∀ i, ∀ t ∈ S.J, ‖S.g i t‖ ≤ g_bound)
    {f_max : ℝ → ℝ} (hf_int : IntervalIntegrable f_max volume S.t₀ S.t₁)
    (hf_bound : ∀ i j, ∀ t ∈ S.J, ‖S.F i t - S.F j t‖ ≤ f_max t) :
    let Φ := ∫ t in S.t₀..S.t₁, (f_max t + ∑ i : Fin k, ‖S.B i t‖)
    S.A_val ≤ (k : ℝ) ^ 2 * (Y + Φ + S.N * g_bound ^ 4 * (S.t₁ - S.t₀)) := by
  intro Φ
  let term : Fin k × Fin k → ℝ → ℝ := fun p t =>
    inner ℝ ((S.r p.1 p.2 t)⁻¹ •
      ((S.v p.1 t - S.v p.2 t) - inner ℝ (S.v p.1 t - S.v p.2 t) (S.nVec p.1 p.2 t) • S.nVec p.1 p.2 t))
      (S.u p.1 t - S.u p.2 t) +
    inner ℝ (S.nVec p.1 p.2 t) (S.uDeriv p.1 t - S.uDeriv p.2 t)
  have hpair : ∀ p ∈ S.simPairs,
      inner ℝ (S.nVec p.1 p.2 S.t₁) (S.u p.1 S.t₁ - S.u p.2 S.t₁) -
      inner ℝ (S.nVec p.1 p.2 S.t₀) (S.u p.1 S.t₀ - S.u p.2 S.t₀) =
      ∫ t in S.t₀..S.t₁, term p t := by
    intro p hp
    have hsim := S.mem_simPairs.mp hp
    have hd_cont : ContinuousOn (fun t => S.x p.1 t - S.x p.2 t) S.J :=
      (S.hx_cont p.1).sub (S.hx_cont p.2)
    have hv_cont : ContinuousOn (fun t => S.v p.1 t - S.v p.2 t) S.J :=
      (S.hv_cont p.1).sub (S.hv_cont p.2)
    have hd_pos : ∀ t ∈ S.J, 0 < ‖S.x p.1 t - S.x p.2 t‖ :=
      S.hsep p.1 p.2 hsim.1 hsim.2
    have hn_int : ∀ t ∈ S.J, S.nVec p.1 p.2 t - S.nVec p.1 p.2 S.t₀ =
        ∫ s in S.t₀..t, (S.r p.1 p.2 s)⁻¹ •
          ((S.v p.1 s - S.v p.2 s) -
            inner ℝ (S.v p.1 s - S.v p.2 s) (S.nVec p.1 p.2 s) • S.nVec p.1 p.2 s) := by
      intro t ht
      have hres := unit_vec_sub_of_integral
        (d := fun s => S.x p.1 s - S.x p.2 s) (v := fun s => S.v p.1 s - S.v p.2 s) ht.1
        (hd_cont.mono (Icc_subset_Icc le_rfl ht.2))
        (hv_cont.mono (Icc_subset_Icc le_rfl ht.2))
        (fun s hs => hd_pos s (Icc_subset_Icc le_rfl ht.2 hs))
        (fun s hs => S.hx_sub_int p.1 p.2 hs.1 ⟨le_rfl, S.ht⟩ (Icc_subset_Icc le_rfl ht.2 hs))
      simpa only [nVec, r] using hres
    have hn_cont : ContinuousOn (S.nVec p.1 p.2) S.J :=
      (hd_cont.norm.inv₀ fun s hs => ne_of_gt (hd_pos s hs)).smul (M := ℝ) hd_cont
    have hn'_int : IntervalIntegrable
        (fun s => (S.r p.1 p.2 s)⁻¹ •
          ((S.v p.1 s - S.v p.2 s) -
            inner ℝ (S.v p.1 s - S.v p.2 s) (S.nVec p.1 p.2 s) • S.nVec p.1 p.2 s))
        volume S.t₀ S.t₁ := by
      refine ContinuousOn.intervalIntegrable_of_Icc S.ht ?_
      refine (hd_cont.norm.inv₀ fun s hs => ne_of_gt (hd_pos s hs)).smul (M := ℝ) ?_
      exact hv_cont.sub ((hv_cont.inner hn_cont).smul (M := ℝ) hn_cont)
    have hu'_int : IntervalIntegrable (fun s => S.uDeriv p.1 s - S.uDeriv p.2 s) volume S.t₀ S.t₁ :=
      (S.uDeriv_intervalIntegrable p.1).sub (S.uDeriv_intervalIntegrable p.2)
    have hu_int : ∀ t ∈ S.J, (S.u p.1 t - S.u p.2 t) - (S.u p.1 S.t₀ - S.u p.2 S.t₀) =
        ∫ s in S.t₀..t, (S.uDeriv p.1 s - S.uDeriv p.2 s) := fun t ht =>
      S.hu_sub_int p.1 p.2 ht.1 ⟨le_rfl, S.ht⟩ ht
    exact inner_sub_inner_of_integral
      (f := S.nVec p.1 p.2)
      (g := fun s => S.u p.1 s - S.u p.2 s)
      (f' := fun s => (S.r p.1 p.2 s)⁻¹ •
        ((S.v p.1 s - S.v p.2 s) -
          inner ℝ (S.v p.1 s - S.v p.2 s) (S.nVec p.1 p.2 s) • S.nVec p.1 p.2 s))
      (g' := fun s => S.uDeriv p.1 s - S.uDeriv p.2 s)
      S.ht hn'_int hu'_int hn_int hu_int
  have hterm_int : ∀ p ∈ S.simPairs, IntervalIntegrable (term p) volume S.t₀ S.t₁ := by
    intro p hp
    have hsim := S.mem_simPairs.mp hp
    have hd_cont : ContinuousOn (fun t => S.x p.1 t - S.x p.2 t) S.J :=
      (S.hx_cont p.1).sub (S.hx_cont p.2)
    have hv_cont : ContinuousOn (fun t => S.v p.1 t - S.v p.2 t) S.J :=
      (S.hv_cont p.1).sub (S.hv_cont p.2)
    have hu_cont : ContinuousOn (fun t => S.u p.1 t - S.u p.2 t) S.J :=
      (S.hu_cont p.1).sub (S.hu_cont p.2)
    have hn_cont : ContinuousOn (S.nVec p.1 p.2) S.J :=
      (hd_cont.norm.inv₀ fun s hs => ne_of_gt (S.hsep p.1 p.2 hsim.1 hsim.2 s hs)).smul (M := ℝ) hd_cont
    have h1 : IntervalIntegrable (fun t =>
        inner ℝ ((S.r p.1 p.2 t)⁻¹ •
          ((S.v p.1 t - S.v p.2 t) - inner ℝ (S.v p.1 t - S.v p.2 t) (S.nVec p.1 p.2 t) • S.nVec p.1 p.2 t))
          (S.u p.1 t - S.u p.2 t)) volume S.t₀ S.t₁ := by
      refine ContinuousOn.intervalIntegrable_of_Icc S.ht ?_
      refine ContinuousOn.inner ?_ hu_cont
      refine (hd_cont.norm.inv₀ fun s hs => ne_of_gt (S.hsep p.1 p.2 hsim.1 hsim.2 s hs)).smul (M := ℝ) ?_
      exact hv_cont.sub ((hv_cont.inner hn_cont).smul (M := ℝ) hn_cont)
    have h2 : IntervalIntegrable (fun t =>
        inner ℝ (S.nVec p.1 p.2 t) (S.uDeriv p.1 t - S.uDeriv p.2 t)) volume S.t₀ S.t₁ := by
      have hu'_int := (S.uDeriv_intervalIntegrable p.1).sub (S.uDeriv_intervalIntegrable p.2)
      have heq : (fun t => inner ℝ (S.nVec p.1 p.2 t) (S.uDeriv p.1 t - S.uDeriv p.2 t)) =
          fun t => ∑ m : Fin 3, S.nVec p.1 p.2 t m * (S.uDeriv p.1 t - S.uDeriv p.2 t) m := by
        funext t
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [heq]
      have hcoord : ∀ m : Fin 3, IntervalIntegrable
          (fun t => S.nVec p.1 p.2 t m * (S.uDeriv p.1 t - S.uDeriv p.2 t) m) volume S.t₀ S.t₁ := by
        intro m
        have hn_m : ContinuousOn (fun t => S.nVec p.1 p.2 t m) (uIcc S.t₀ S.t₁) := by
          rw [uIcc_of_le S.ht]
          exact (EuclideanSpace.proj m).continuous.comp_continuousOn hn_cont
        exact (intervalIntegrable_coord S.ht hu'_int m).continuousOn_mul hn_m
      simp_rw [Fin.sum_univ_three]
      exact ((hcoord 0).add (hcoord 1)).add (hcoord 2)
    exact h1.add h2
  have hP_diff : S.P_val S.t₁ - S.P_val S.t₀ =
      ∫ t in S.t₀..S.t₁, (1 / 2 : ℝ) * ∑ p ∈ S.simPairs, term p t := by
    have hsum_int :
        ∑ p ∈ S.simPairs, ∫ t in S.t₀..S.t₁, term p t =
        ∫ t in S.t₀..S.t₁, ∑ p ∈ S.simPairs, term p t := by
      symm
      exact integral_finset_sum_real S.simPairs hterm_int
    unfold P_val
    rw [← mul_sub, ← Finset.sum_sub_distrib, intervalIntegral.integral_const_mul]
    congr 1
    rw [← hsum_int]
    exact Finset.sum_congr rfl fun p hp => hpair p hp
  have hlower_pt : ∀ t ∈ S.J,
      S.N⁻¹ * S.S_nu 2 t - (k : ℝ) ^ 2 * (f_max t + ∑ i : Fin k, ‖S.B i t‖) -
        (k : ℝ) ^ 2 * (S.N * g_bound ^ 4) ≤
      (1 / 2 : ℝ) * ∑ p ∈ S.simPairs, term p t := by
    intro t ht
    have hsplit_sum :
        (1 / 2 : ℝ) * ∑ p ∈ S.simPairs, term p t =
        ((1 / 2 : ℝ) * ∑ p ∈ S.simPairs,
          inner ℝ ((S.r p.1 p.2 t)⁻¹ •
            ((S.v p.1 t - S.v p.2 t) -
              inner ℝ (S.v p.1 t - S.v p.2 t) (S.nVec p.1 p.2 t) • S.nVec p.1 p.2 t))
            (S.u p.1 t - S.u p.2 t)) +
        ((1 / 2 : ℝ) * ∑ p ∈ S.simPairs,
          inner ℝ (S.nVec p.1 p.2 t) (S.coulombForce p.1 t - S.coulombForce p.2 t)) +
        ((1 / 2 : ℝ) * ∑ p ∈ S.simPairs,
          inner ℝ (S.nVec p.1 p.2 t) ((S.F p.1 t - S.F p.2 t) + (S.B p.1 t - S.B p.2 t))) := by
      have hterm_eq : ∀ p : Fin k × Fin k,
          term p t =
          inner ℝ ((S.r p.1 p.2 t)⁻¹ •
            ((S.v p.1 t - S.v p.2 t) -
              inner ℝ (S.v p.1 t - S.v p.2 t) (S.nVec p.1 p.2 t) • S.nVec p.1 p.2 t))
            (S.u p.1 t - S.u p.2 t) +
          inner ℝ (S.nVec p.1 p.2 t) (S.coulombForce p.1 t - S.coulombForce p.2 t) +
          inner ℝ (S.nVec p.1 p.2 t) ((S.F p.1 t - S.F p.2 t) + (S.B p.1 t - S.B p.2 t)) := by
        intro p
        simp only [term]
        have hu : S.uDeriv p.1 t - S.uDeriv p.2 t =
            (S.coulombForce p.1 t - S.coulombForce p.2 t) +
            ((S.F p.1 t - S.F p.2 t) + (S.B p.1 t - S.B p.2 t)) := by
          simp only [uDeriv, coulombForce]; abel
        rw [hu, inner_add_right]; ring
      simp_rw [hterm_eq, Finset.sum_add_distrib]
      ring
    rw [hsplit_sum]
    have hpart1 :
        -(S.N⁻¹ * S.S_nu 2 t + (k : ℝ) ^ 2 * (S.N * g_bound ^ 4)) ≤
        (1 / 2 : ℝ) * ∑ p ∈ S.simPairs,
          inner ℝ ((S.r p.1 p.2 t)⁻¹ •
            ((S.v p.1 t - S.v p.2 t) -
              inner ℝ (S.v p.1 t - S.v p.2 t) (S.nVec p.1 p.2 t) • S.nVec p.1 p.2 t))
            (S.u p.1 t - S.u p.2 t) := by
      have hsum_ge :
          ∑ p ∈ S.simPairs, -(S.N⁻¹ * (S.r p.1 p.2 t ^ 2)⁻¹ + S.N * g_bound ^ 4 / 4) ≤
          ∑ p ∈ S.simPairs,
            inner ℝ ((S.r p.1 p.2 t)⁻¹ •
              ((S.v p.1 t - S.v p.2 t) -
                inner ℝ (S.v p.1 t - S.v p.2 t) (S.nVec p.1 p.2 t) • S.nVec p.1 p.2 t))
              (S.u p.1 t - S.u p.2 t) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hsim := S.mem_simPairs.mp hp
        have hv_eq : S.v p.1 t - S.v p.2 t = (S.u p.1 t - S.u p.2 t) + (S.g p.1 t - S.g p.2 t) := by
          rw [S.hv_eq p.1 t ht, S.hv_eq p.2 t ht]; abel
        rw [hv_eq]
        refine unit_vec_deriv_inner_lower (S.hsep p.1 p.2 hsim.1 hsim.2 t ht) S.hN
          (S.norm_nVec hsim ht) ?_
        calc ‖S.g p.1 t - S.g p.2 t‖
            ≤ ‖S.g p.1 t‖ + ‖S.g p.2 t‖ := norm_sub_le _ _
          _ ≤ g_bound + g_bound := add_le_add (hg p.1 t ht) (hg p.2 t ht)
          _ = 2 * g_bound := by ring
      have hcard := S.card_simPairs_le
      have hN := S.hN
      have hNg4 : 0 ≤ S.N * g_bound ^ 4 := by positivity
      have hcalc :
          (1 / 2 : ℝ) * ∑ p ∈ S.simPairs, -(S.N⁻¹ * (S.r p.1 p.2 t ^ 2)⁻¹ + S.N * g_bound ^ 4 / 4) =
          -(S.N⁻¹ * S.S_nu 2 t + (S.simPairs.card : ℝ) * (S.N * g_bound ^ 4) / 8) := by
        rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        unfold S_nu; ring
      nlinarith
    have hpart2 := S.coulomb_virial_lower ht
    have hpart3 :
        -(k : ℝ) ^ 2 * (f_max t + ∑ i : Fin k, ‖S.B i t‖) ≤
        (1 / 2 : ℝ) * ∑ p ∈ S.simPairs,
          inner ℝ (S.nVec p.1 p.2 t) ((S.F p.1 t - S.F p.2 t) + (S.B p.1 t - S.B p.2 t)) := by
      by_cases hk : k = 0
      · subst hk; simp [simPairs]
      have hsum_ge :
          ∑ _p ∈ S.simPairs, -(f_max t + ∑ i : Fin k, ‖S.B i t‖) ≤
          ∑ p ∈ S.simPairs,
            inner ℝ (S.nVec p.1 p.2 t) ((S.F p.1 t - S.F p.2 t) + (S.B p.1 t - S.B p.2 t)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hsim := S.mem_simPairs.mp hp
        have hcs : |inner ℝ (S.nVec p.1 p.2 t) ((S.F p.1 t - S.F p.2 t) + (S.B p.1 t - S.B p.2 t))| ≤
            ‖S.nVec p.1 p.2 t‖ * ‖(S.F p.1 t - S.F p.2 t) + (S.B p.1 t - S.B p.2 t)‖ :=
          abs_real_inner_le_norm _ _
        rw [S.norm_nVec hsim ht, one_mul] at hcs
        have hB1 : ‖S.B p.1 t‖ + ‖S.B p.2 t‖ ≤ ∑ i : Fin k, ‖S.B i t‖ := by
          have hsub : ({p.1, p.2} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => norm_nonneg (S.B i t)
          rwa [Finset.sum_pair hsim.2] at hle
        have hnorm : ‖(S.F p.1 t - S.F p.2 t) + (S.B p.1 t - S.B p.2 t)‖ ≤
            f_max t + ∑ i : Fin k, ‖S.B i t‖ := by
          calc ‖(S.F p.1 t - S.F p.2 t) + (S.B p.1 t - S.B p.2 t)‖
              ≤ ‖S.F p.1 t - S.F p.2 t‖ + ‖S.B p.1 t - S.B p.2 t‖ := norm_add_le _ _
            _ ≤ f_max t + (‖S.B p.1 t‖ + ‖S.B p.2 t‖) :=
                add_le_add (hf_bound p.1 p.2 t ht) (norm_sub_le _ _)
            _ ≤ f_max t + ∑ i : Fin k, ‖S.B i t‖ := by linarith
        linarith [neg_abs_le (inner ℝ (S.nVec p.1 p.2 t) ((S.F p.1 t - S.F p.2 t) + (S.B p.1 t - S.B p.2 t)))]
      have hcard := S.card_simPairs_le
      have hf_nonneg : 0 ≤ f_max t + ∑ i : Fin k, ‖S.B i t‖ := by
        have h0' : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
        have h0 : 0 ≤ f_max t := by simpa using hf_bound h0' h0' t ht
        have hB : 0 ≤ ∑ i : Fin k, ‖S.B i t‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
        linarith
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
      nlinarith
    linarith
  have hB_norm_int : IntervalIntegrable (fun t => ∑ i : Fin k, ‖S.B i t‖) volume S.t₀ S.t₁ :=
    intervalIntegrable_finset_sum_real Finset.univ fun i _ => (S.hB_int i).norm
  have hlhs_int : IntervalIntegrable
      (fun t => S.N⁻¹ * S.S_nu 2 t - (k : ℝ) ^ 2 * (f_max t + ∑ i : Fin k, ‖S.B i t‖) -
        (k : ℝ) ^ 2 * (S.N * g_bound ^ 4)) volume S.t₀ S.t₁ :=
    (((S.S_nu_intervalIntegrable 2).const_mul S.N⁻¹).sub
      ((hf_int.add hB_norm_int).const_mul ((k : ℝ) ^ 2))).sub intervalIntegrable_const
  have hrhs_int : IntervalIntegrable
      (fun t => (1 / 2 : ℝ) * ∑ p ∈ S.simPairs, term p t) volume S.t₀ S.t₁ :=
    (intervalIntegrable_finset_sum_real S.simPairs hterm_int).const_mul (1 / 2 : ℝ)
  have hint_le := intervalIntegral.integral_mono_on S.ht hlhs_int hrhs_int hlower_pt
  rw [← hP_diff] at hint_le
  have hlhs_eval :
      ∫ t in S.t₀..S.t₁,
        (S.N⁻¹ * S.S_nu 2 t - (k : ℝ) ^ 2 * (f_max t + ∑ i : Fin k, ‖S.B i t‖) -
          (k : ℝ) ^ 2 * (S.N * g_bound ^ 4)) =
      S.A_val - (k : ℝ) ^ 2 * Φ - (k : ℝ) ^ 2 * (S.N * g_bound ^ 4 * (S.t₁ - S.t₀)) := by
    rw [intervalIntegral.integral_sub
        (((S.S_nu_intervalIntegrable 2).const_mul S.N⁻¹).sub
          ((hf_int.add hB_norm_int).const_mul ((k : ℝ) ^ 2)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub
        ((S.S_nu_intervalIntegrable 2).const_mul S.N⁻¹)
        ((hf_int.add hB_norm_int).const_mul ((k : ℝ) ^ 2)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    unfold A_val
    ring
  rw [hlhs_eval] at hint_le
  have hP_bound : ∀ t ∈ S.J, |S.P_val t| ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * Y := by
    intro t ht
    unfold P_val
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |∑ p ∈ S.simPairs, inner ℝ (S.nVec p.1 p.2 t) (S.u p.1 t - S.u p.2 t)| ≤
        (S.simPairs.card : ℝ) * Y := by
      calc |∑ p ∈ S.simPairs, inner ℝ (S.nVec p.1 p.2 t) (S.u p.1 t - S.u p.2 t)|
          ≤ ∑ p ∈ S.simPairs, |inner ℝ (S.nVec p.1 p.2 t) (S.u p.1 t - S.u p.2 t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ S.simPairs, Y := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hsim := S.mem_simPairs.mp hp
            calc |inner ℝ (S.nVec p.1 p.2 t) (S.u p.1 t - S.u p.2 t)|
                ≤ ‖S.nVec p.1 p.2 t‖ * ‖S.u p.1 t - S.u p.2 t‖ := abs_real_inner_le_norm _ _
              _ = ‖S.u p.1 t - S.u p.2 t‖ := by rw [S.norm_nVec hsim ht, one_mul]
              _ ≤ Y := hY p.1 p.2 t ht
        _ = (S.simPairs.card : ℝ) * Y := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := S.card_simPairs_le
    nlinarith
  have hP1 := hP_bound S.t₁ ⟨S.ht, le_rfl⟩
  have hP0 := hP_bound S.t₀ ⟨le_rfl, S.ht⟩
  have hPdiff_le : S.P_val S.t₁ - S.P_val S.t₀ ≤ (k : ℝ) ^ 2 * Y := by
    linarith [le_abs_self (S.P_val S.t₁), neg_abs_le (S.P_val S.t₀)]
  linarith

/-- Variation bound on `u_i - u_j`: `∫_J ‖u_i' - u_j'‖ ≤ 2 A + Φ`. -/
theorem uDiff_variation_bound (i j : Fin k)
    {f_max : ℝ → ℝ} (hf_int : IntervalIntegrable f_max volume S.t₀ S.t₁)
    (hf_bound : ∀ a b, ∀ t ∈ S.J, ‖S.F a t - S.F b t‖ ≤ f_max t) :
    let Φ := ∫ t in S.t₀..S.t₁, (f_max t + ∑ l : Fin k, ‖S.B l t‖)
    ∫ t in S.t₀..S.t₁, ‖S.uDeriv i t - S.uDeriv j t‖ ≤ 2 * S.A_val + Φ := by
  intro Φ
  have hB_norm_int : IntervalIntegrable (fun t => ∑ l : Fin k, ‖S.B l t‖) volume S.t₀ S.t₁ :=
    intervalIntegrable_finset_sum_real Finset.univ fun l _ => (S.hB_int l).norm
  have hpt : ∀ t ∈ S.J,
      ‖S.uDeriv i t - S.uDeriv j t‖ ≤
        2 * S.N⁻¹ * S.S_nu 2 t + (f_max t + ∑ l : Fin k, ‖S.B l t‖) := by
    intro t ht
    have hsingle : ∀ a : Fin k, ‖S.coulombForce a t‖ ≤ S.N⁻¹ * S.S_nu 2 t := by
      intro a
      unfold coulombForce
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr S.hN)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr S.hN.le)
      calc ‖∑ l ∈ S.partners a, coulombK (S.x a t - S.x l t)‖
          ≤ ∑ l ∈ S.partners a, (S.r a l t ^ 2)⁻¹ := by
            calc ‖∑ l ∈ S.partners a, coulombK (S.x a t - S.x l t)‖
                ≤ ∑ l ∈ S.partners a, ‖coulombK (S.x a t - S.x l t)‖ := norm_sum_le _ _
              _ = ∑ l ∈ S.partners a, (S.r a l t ^ 2)⁻¹ :=
                  Finset.sum_congr rfl fun l _ => norm_coulombK _
        _ ≤ S.S_nu 2 t := by
            let s₁ : Finset (Fin k × Fin k) := (S.partners a).image (fun l => (a, l))
            let s₂ : Finset (Fin k × Fin k) := (S.partners a).image (fun l => (l, a))
            have hdisj : Disjoint s₁ s₂ := by
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              rw [Finset.mem_image] at hp1 hp2
              rcases hp1 with ⟨l₁, hl₁, rfl⟩
              rcases hp2 with ⟨l₂, _, h2⟩
              have heq : l₁ = a := (congrArg Prod.snd h2).symm
              exact (S.mem_partners.mp hl₁).2 heq.symm
            have hsub : s₁ ∪ s₂ ⊆ S.simPairs := by
              intro p hp
              rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
              rcases hp with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
              · exact S.mem_simPairs.mpr (S.mem_partners.mp hl)
              · exact S.mem_simPairs.mpr (S.sim_symm (S.mem_partners.mp hl))
            have hle := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun p : Fin k × Fin k => (S.r p.1 p.2 t ^ 2)⁻¹) hsub fun p _ _ =>
              inv_nonneg.mpr (pow_nonneg (norm_nonneg (S.x p.1 t - S.x p.2 t)) 2)
            rw [Finset.sum_union hdisj,
              Finset.sum_image (f := fun p : Fin k × Fin k => (S.r p.1 p.2 t ^ 2)⁻¹)
                (fun l₁ _ l₂ _ h => congrArg Prod.snd h),
              Finset.sum_image (f := fun p : Fin k × Fin k => (S.r p.1 p.2 t ^ 2)⁻¹)
                (fun l₁ _ l₂ _ h => congrArg Prod.fst h)] at hle
            have heq2 : ∑ l ∈ S.partners a, (S.r l a t ^ 2)⁻¹ =
                ∑ l ∈ S.partners a, (S.r a l t ^ 2)⁻¹ :=
              Finset.sum_congr rfl fun l _ => by simp [r, norm_sub_rev]
            rw [heq2] at hle
            unfold S_nu; linarith
    have hB_le : ‖S.B i t - S.B j t‖ ≤ ∑ l : Fin k, ‖S.B l t‖ := by
      by_cases hij : i = j
      · subst hij; simp [Finset.sum_nonneg fun l _ => norm_nonneg (S.B l t)]
      · have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => norm_nonneg (S.B l t)
        rw [Finset.sum_pair hij] at hle
        exact (norm_sub_le _ _).trans hle
    have hu : S.uDeriv i t - S.uDeriv j t =
        (S.coulombForce i t - S.coulombForce j t) + (S.F i t - S.F j t) + (S.B i t - S.B j t) := by
      simp only [uDeriv, coulombForce]; abel
    have h1 : ‖S.uDeriv i t - S.uDeriv j t‖ ≤
        ‖S.coulombForce i t - S.coulombForce j t‖ + ‖S.F i t - S.F j t‖ + ‖S.B i t - S.B j t‖ := by
      rw [hu]
      have ha := norm_add_le ((S.coulombForce i t - S.coulombForce j t) + (S.F i t - S.F j t))
        (S.B i t - S.B j t)
      have hb := norm_add_le (S.coulombForce i t - S.coulombForce j t) (S.F i t - S.F j t)
      linarith
    have h2 : ‖S.coulombForce i t - S.coulombForce j t‖ ≤ 2 * S.N⁻¹ * S.S_nu 2 t := by
      linarith [norm_sub_le (S.coulombForce i t) (S.coulombForce j t), hsingle i, hsingle j]
    have h3 : ‖S.F i t - S.F j t‖ ≤ f_max t := hf_bound i j t ht
    linarith
  have hint_lhs : IntervalIntegrable (fun t => ‖S.uDeriv i t - S.uDeriv j t‖) volume S.t₀ S.t₁ :=
    ((S.uDeriv_intervalIntegrable i).sub (S.uDeriv_intervalIntegrable j)).norm
  have hint_rhs : IntervalIntegrable
      (fun t => 2 * S.N⁻¹ * S.S_nu 2 t + (f_max t + ∑ l : Fin k, ‖S.B l t‖)) volume S.t₀ S.t₁ :=
    ((S.S_nu_intervalIntegrable 2).const_mul (2 * S.N⁻¹)).add (hf_int.add hB_norm_int)
  have hle := intervalIntegral.integral_mono_on S.ht hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_add ((S.S_nu_intervalIntegrable 2).const_mul (2 * S.N⁻¹))
      (hf_int.add hB_norm_int),
    intervalIntegral.integral_const_mul] at hle
  unfold A_val
  linarith

/-- Integral identity for the potential energy `N⁻¹ S_1`:
`N⁻¹ S_1(b) - N⁻¹ S_1(a) = ∫_a^b potDeriv(t) dt`. -/
lemma pot_sub_eq_integral {a b : ℝ} (hab : a ≤ b) (ha : a ∈ S.J) (hb : b ∈ S.J) :
    S.N⁻¹ * S.S_nu 1 b - S.N⁻¹ * S.S_nu 1 a = ∫ t in a..b, S.potDeriv t := by
  have hsub : Icc a b ⊆ S.J := Icc_subset_Icc ha.1 hb.2
  have hpair : ∀ p ∈ S.simPairs,
      (S.r p.1 p.2 b)⁻¹ - (S.r p.1 p.2 a)⁻¹ =
        ∫ t in a..b, -inner ℝ (S.v p.1 t - S.v p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) := by
    intro p hp
    have hsim := S.mem_simPairs.mp hp
    have hres := inv_norm_sub_of_integral
      (d := fun t => S.x p.1 t - S.x p.2 t) (v := fun t => S.v p.1 t - S.v p.2 t) hab
      (((S.hx_cont p.1).sub (S.hx_cont p.2)).mono hsub)
      (((S.hv_cont p.1).sub (S.hv_cont p.2)).mono hsub)
      (fun t ht => S.hsep p.1 p.2 hsim.1 hsim.2 t (hsub ht))
      (fun t ht => S.hx_sub_int p.1 p.2 ht.1 ha (hsub ht))
    simpa only [r] using hres
  have hint_p : ∀ p ∈ S.simPairs, IntervalIntegrable
      (fun t => -inner ℝ (S.v p.1 t - S.v p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))) volume a b := by
    intro p hp
    have hsim := S.mem_simPairs.mp hp
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact ((((S.hv_cont p.1).sub (S.hv_cont p.2)).mono hsub).inner
      ((S.coulombK_continuousOn hsim).mono hsub)).neg
  unfold S_nu potDeriv
  simp only [pow_one]
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ p ∈ S.simPairs, ((S.r p.1 p.2 b)⁻¹ - (S.r p.1 p.2 a)⁻¹) =
      -∫ t in a..b, ∑ p ∈ S.simPairs,
        inner ℝ (S.v p.1 t - S.v p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) := by
    have h1 : ∑ p ∈ S.simPairs, ((S.r p.1 p.2 b)⁻¹ - (S.r p.1 p.2 a)⁻¹) =
        ∫ t in a..b, ∑ p ∈ S.simPairs,
          (-inner ℝ (S.v p.1 t - S.v p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))) := by
      rw [integral_finset_sum_real S.simPairs hint_p]
      exact Finset.sum_congr rfl hpair
    rw [h1]
    simp_rw [Finset.sum_neg_distrib, intervalIntegral.integral_neg]
  rw [hsum, intervalIntegral.integral_const_mul]
  ring

/-- Potential energy variation bound: if `‖v_i - v_j‖ ≤ 2 U` on `J`, then
`∫_J |potDeriv(t)| dt ≤ 2 U A`. -/
theorem potDeriv_integral_bound {U : ℝ} (hU : ∀ i j, ∀ t ∈ S.J, ‖S.v i t - S.v j t‖ ≤ 2 * U) :
    ∫ t in S.t₀..S.t₁, |S.potDeriv t| ≤ 2 * U * S.A_val := by
  have hpt : ∀ t ∈ S.J, |S.potDeriv t| ≤ 2 * U * (S.N⁻¹ * S.S_nu 2 t) := by
    intro t ht
    unfold potDeriv
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (inv_pos.mpr S.hN)]
    have hsum : |∑ p ∈ S.simPairs, inner ℝ (S.v p.1 t - S.v p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))| ≤
        2 * U * ∑ p ∈ S.simPairs, (S.r p.1 p.2 t ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      calc |∑ p ∈ S.simPairs, inner ℝ (S.v p.1 t - S.v p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))|
          ≤ ∑ p ∈ S.simPairs, |inner ℝ (S.v p.1 t - S.v p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ S.simPairs, 2 * U * (S.r p.1 p.2 t ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun p _ => ?_
            calc |inner ℝ (S.v p.1 t - S.v p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))|
                ≤ ‖S.v p.1 t - S.v p.2 t‖ * ‖coulombK (S.x p.1 t - S.x p.2 t)‖ :=
                  abs_real_inner_le_norm _ _
              _ = ‖S.v p.1 t - S.v p.2 t‖ * (S.r p.1 p.2 t ^ 2)⁻¹ := by rw [norm_coulombK]; rfl
              _ ≤ 2 * U * (S.r p.1 p.2 t ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_right (hU p.1 p.2 t ht)
                    (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2))
    have hcalc : 2 * U * (S.N⁻¹ * S.S_nu 2 t) =
        (1 / 2 : ℝ) * S.N⁻¹ * (2 * U * ∑ p ∈ S.simPairs, (S.r p.1 p.2 t ^ 2)⁻¹) := by
      unfold S_nu; ring
    rw [hcalc]
    have hN := S.hN
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hint_lhs : IntervalIntegrable (fun t => |S.potDeriv t|) volume S.t₀ S.t₁ :=
    S.potDeriv_continuousOn.abs.intervalIntegrable_of_Icc S.ht
  have hint_rhs : IntervalIntegrable (fun t => 2 * U * (S.N⁻¹ * S.S_nu 2 t)) volume S.t₀ S.t₁ :=
    ((S.S_nu_intervalIntegrable 2).const_mul S.N⁻¹).const_mul (2 * U)
  have hle := intervalIntegral.integral_mono_on S.ht hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
  exact hle

/-- Relative-energy oscillation bound (`eq:TVu` second line):
`|H(b) - H(a)| ≤ k Y Φ + 2 g A` for all `a, b ∈ J`. -/
theorem H_osc_bound {Y g_bound : ℝ} (hY_nonneg : 0 ≤ Y) (hg_nonneg : 0 ≤ g_bound)
    (hY : ∀ i j, ∀ t ∈ S.J, ‖S.u i t - S.u j t‖ ≤ Y)
    (hg : ∀ i, ∀ t ∈ S.J, ‖S.g i t‖ ≤ g_bound)
    {f_max : ℝ → ℝ} (hf_int : IntervalIntegrable f_max volume S.t₀ S.t₁)
    (hf_bound : ∀ i j, ∀ t ∈ S.J, ‖S.F i t - S.F j t‖ ≤ f_max t)
    {a b : ℝ} (ha : a ∈ S.J) (hb : b ∈ S.J) :
    let Φ := ∫ t in S.t₀..S.t₁, (f_max t + ∑ i : Fin k, ‖S.B i t‖)
    |S.H_val b - S.H_val a| ≤ (k : ℝ) * Y * Φ + 2 * g_bound * S.A_val := by
  intro Φ
  suffices hle : ∀ a b : ℝ, a ≤ b → a ∈ S.J → b ∈ S.J →
      |S.H_val b - S.H_val a| ≤ (k : ℝ) * Y * Φ + 2 * g_bound * S.A_val by
    rcases le_total a b with hab | hba
    · exact hle a b hab ha hb
    · rw [abs_sub_comm]; exact hle b a hba hb ha
  clear ha hb a b
  intro a b hab ha hb
  by_cases hk : k = 0
  · subst hk
    simp [H_val, S_nu, simPairs]
    exact mul_nonneg (by positivity) S.A_val_nonneg
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hsub : Icc a b ⊆ S.J := Icc_subset_Icc ha.1 hb.2
  let uMeanDeriv : ℝ → R3 := fun t => (k : ℝ)⁻¹ • ∑ i : Fin k, S.uDeriv i t
  have huMean'_int : IntervalIntegrable uMeanDeriv volume a b := by
    refine (intervalIntegrable_finset_sum_r3 Finset.univ fun i _ => ?_).smul (k : ℝ)⁻¹
    exact (S.uDeriv_intervalIntegrable i).mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le S.ht]; exact hsub)
  have hu_sub_int : ∀ i : Fin k, ∀ t ∈ Icc a b,
      (S.u i t - S.uMean t) - (S.u i a - S.uMean a) =
        ∫ s in a..t, (S.uDeriv i s - uMeanDeriv s) := by
    intro i t ht
    have hsub_t : Icc a t ⊆ S.J := Icc_subset_Icc ha.1 (ht.2.trans hb.2)
    have h1 : S.u i t - S.u i a = ∫ s in a..t, S.uDeriv i s := S.hu_int i a ha t (hsub ht)
    have hsum : S.uMean t - S.uMean a = ∫ s in a..t, uMeanDeriv s := by
      unfold uMean uMeanDeriv
      rw [← smul_sub, ← Finset.sum_sub_distrib, intervalIntegral.integral_smul]
      congr 1
      have hint_j : ∀ j : Fin k, IntervalIntegrable (S.uDeriv j) volume a t := fun j =>
        (S.uDeriv_intervalIntegrable j).mono_set
          (by rw [uIcc_of_le ht.1, uIcc_of_le S.ht]; exact hsub_t)
      rw [integral_finset_sum_r3 Finset.univ fun j _ => hint_j j]
      exact Finset.sum_congr rfl fun j _ => S.hu_int j a ha t (hsub ht)
    have hint1 : IntervalIntegrable (S.uDeriv i) volume a t :=
      (S.uDeriv_intervalIntegrable i).mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le S.ht]; exact hsub_t)
    have hint2 : IntervalIntegrable uMeanDeriv volume a t :=
      huMean'_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht))
    rw [intervalIntegral.integral_sub hint1 hint2, ← h1, ← hsum]
    abel
  have hkin_i : ∀ i : Fin k,
      (1 / 2 : ℝ) * ‖S.u i b - S.uMean b‖ ^ 2 - (1 / 2 : ℝ) * ‖S.u i a - S.uMean a‖ ^ 2 =
        ∫ t in a..b, inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t - uMeanDeriv t) := by
    intro i
    have hi_int : IntervalIntegrable (S.uDeriv i) volume a b :=
      (S.uDeriv_intervalIntegrable i).mono_set
        (by rw [uIcc_of_le hab, uIcc_of_le S.ht]; exact hsub)
    exact half_norm_sq_sub_of_integral
      (u := fun t => S.u i t - S.uMean t)
      (u' := fun t => S.uDeriv i t - uMeanDeriv t)
      hab (hi_int.sub huMean'_int) (hu_sub_int i)
  have hkin_int : ∀ i : Fin k, IntervalIntegrable
      (fun t => inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t - uMeanDeriv t)) volume a b := by
    intro i
    have hu_cont : ContinuousOn (fun t => S.u i t - S.uMean t) (Icc a b) := by
      refine ((S.hu_cont i).mono hsub).sub ?_
      unfold uMean
      refine ContinuousOn.const_smul ?_ (k : ℝ)⁻¹
      exact continuousOn_finset_sum_r3 Finset.univ fun j _ => (S.hu_cont j).mono hsub
    have hu'_int : IntervalIntegrable (fun t => S.uDeriv i t - uMeanDeriv t) volume a b :=
      ((S.uDeriv_intervalIntegrable i).mono_set
        (by rw [uIcc_of_le hab, uIcc_of_le S.ht]; exact hsub)).sub huMean'_int
    have heq : (fun t => inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t - uMeanDeriv t)) =
        fun t => ∑ m : Fin 3, (S.u i t - S.uMean t) m * (S.uDeriv i t - uMeanDeriv t) m := by
      funext t; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    rw [heq]
    have hcoord : ∀ m : Fin 3, IntervalIntegrable
        (fun t => (S.u i t - S.uMean t) m * (S.uDeriv i t - uMeanDeriv t) m) volume a b := by
      intro m
      have hcm : ContinuousOn (fun t => (S.u i t - S.uMean t) m) (uIcc a b) := by
        rw [uIcc_of_le hab]
        exact (EuclideanSpace.proj m).continuous.comp_continuousOn hu_cont
      exact (intervalIntegrable_coord hab hu'_int m).continuousOn_mul hcm
    simp_rw [Fin.sum_univ_three]
    exact ((hcoord 0).add (hcoord 1)).add (hcoord 2)
  have hpot_int : IntervalIntegrable S.potDeriv volume a b :=
    (S.potDeriv_continuousOn.mono hsub).intervalIntegrable_of_Icc hab
  have hH_diff : S.H_val b - S.H_val a =
      ∫ t in a..b, ((∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t - uMeanDeriv t)) +
        S.potDeriv t) := by
    have hkin_sum :
        (1 / 2 : ℝ) * (∑ i : Fin k, ‖S.u i b - S.uMean b‖ ^ 2) -
        (1 / 2 : ℝ) * (∑ i : Fin k, ‖S.u i a - S.uMean a‖ ^ 2) =
        ∫ t in a..b, ∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t - uMeanDeriv t) := by
      rw [integral_finset_sum_real Finset.univ fun i _ => hkin_int i,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hkin_i i
    have hpot := S.pot_sub_eq_integral hab ha hb
    unfold H_val
    have : ((1 / 2 : ℝ) * (∑ i : Fin k, ‖S.u i b - S.uMean b‖ ^ 2) + S.N⁻¹ * S.S_nu 1 b) -
        ((1 / 2 : ℝ) * (∑ i : Fin k, ‖S.u i a - S.uMean a‖ ^ 2) + S.N⁻¹ * S.S_nu 1 a) =
        ((1 / 2 : ℝ) * (∑ i : Fin k, ‖S.u i b - S.uMean b‖ ^ 2) -
         (1 / 2 : ℝ) * (∑ i : Fin k, ‖S.u i a - S.uMean a‖ ^ 2)) +
        (S.N⁻¹ * S.S_nu 1 b - S.N⁻¹ * S.S_nu 1 a) := by ring
    rw [this, hkin_sum, hpot,
      ← intervalIntegral.integral_add
        (intervalIntegrable_finset_sum_real Finset.univ fun i _ => hkin_int i) hpot_int]
  have hpt_H : ∀ t ∈ Icc a b,
      |(∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t - uMeanDeriv t)) + S.potDeriv t| ≤
        (k : ℝ) * Y * (f_max t + ∑ i : Fin k, ‖S.B i t‖) + 2 * g_bound * (S.N⁻¹ * S.S_nu 2 t) := by
    intro t ht
    have htJ : t ∈ S.J := hsub ht
    have hsum_zero : ∑ i : Fin k, (S.u i t - S.uMean t) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      unfold uMean
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (ne_of_gt hk_pos), one_smul, sub_self]
    have hdrop :
        ∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t - uMeanDeriv t) =
        ∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t) := by
      simp_rw [inner_sub_right]
      rw [Finset.sum_sub_distrib, ← sum_inner, hsum_zero, inner_zero_left, sub_zero]
    rw [hdrop]
    have hsplit :
        ∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t) =
        (∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.coulombForce i t)) +
        (∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.F i t)) +
        (∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.B i t)) := by
      have : ∀ i : Fin k,
          inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t) =
          inner ℝ (S.u i t - S.uMean t) (S.coulombForce i t) +
          inner ℝ (S.u i t - S.uMean t) (S.F i t) +
          inner ℝ (S.u i t - S.uMean t) (S.B i t) := by
        intro i; simp only [uDeriv, coulombForce, inner_add_right]
      simp_rw [this, Finset.sum_add_distrib]
    rw [hsplit]
    have hcoul :
        (∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.coulombForce i t)) + S.potDeriv t =
        -(1 / 2 : ℝ) * S.N⁻¹ *
          ∑ p ∈ S.simPairs, inner ℝ (S.g p.1 t - S.g p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) := by
      have hwork :
          ∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.coulombForce i t) =
          (1 / 2 : ℝ) * S.N⁻¹ *
            ∑ p ∈ S.simPairs, inner ℝ (S.u p.1 t - S.u p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) := by
        have hFsum : ∑ i : Fin k, S.coulombForce i t = 0 := by
          simp only [coulombForce, ← Finset.smul_sum]
          have h0 : ∑ i : Fin k, ∑ j ∈ S.partners i, coulombK (S.x i t - S.x j t) = 0 := by
            have hsig :
                ∑ i : Fin k, ∑ j ∈ S.partners i, coulombK (S.x i t - S.x j t) =
                ∑ p ∈ S.simPairs, coulombK (S.x p.1 t - S.x p.2 t) := by
              rw [Finset.sum_sigma']
              refine Finset.sum_nbij (fun s => (s.1, s.2)) ?_ ?_ ?_ ?_
              · intro s hs; simp only [Finset.mem_sigma, S.mem_partners] at hs; exact S.mem_simPairs.mpr hs.2
              · intro s₁ _ s₂ _ h; rcases s₁ with ⟨i₁, j₁⟩; rcases s₂ with ⟨i₂, j₂⟩
                simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
              · intro p hp; refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
                simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, S.mem_partners]
                exact S.mem_simPairs.mp (Finset.mem_coe.mp hp)
              · intro s _; rfl
            rw [hsig]
            have hneg : ∑ p ∈ S.simPairs, coulombK (S.x p.1 t - S.x p.2 t) =
                -∑ p ∈ S.simPairs, coulombK (S.x p.1 t - S.x p.2 t) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
              · intro p hp; exact S.mem_simPairs.mpr (S.sim_symm (S.mem_simPairs.mp hp))
              · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
              · intro p hp; exact ⟨(p.2, p.1), S.mem_simPairs.mpr (S.sim_symm (S.mem_simPairs.mp hp)), by simp⟩
              · intro p _
                dsimp only
                have : S.x p.2 t - S.x p.1 t = -(S.x p.1 t - S.x p.2 t) := by abel
                rw [this, coulombK_neg, neg_neg]
            have h2 : (2 : ℝ) • ∑ p ∈ S.simPairs, coulombK (S.x p.1 t - S.x p.2 t) = 0 := by
              rw [two_smul]
              conv_lhs => arg 2; rw [hneg]
              abel
            exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
          rw [h0, smul_zero]
        have hdrop_mean :
            ∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.coulombForce i t) =
            ∑ i : Fin k, inner ℝ (S.u i t) (S.coulombForce i t) := by
          simp_rw [inner_sub_left]
          rw [Finset.sum_sub_distrib, ← inner_sum, hFsum, inner_zero_right, sub_zero]
        rw [hdrop_mean]
        have hsig :
            ∑ i : Fin k, inner ℝ (S.u i t) (S.coulombForce i t) =
            S.N⁻¹ * ∑ p ∈ S.simPairs, inner ℝ (S.u p.1 t) (coulombK (S.x p.1 t - S.x p.2 t)) := by
          have h1 : ∀ i : Fin k, inner ℝ (S.u i t) (S.coulombForce i t) =
              S.N⁻¹ * ∑ j ∈ S.partners i, inner ℝ (S.u i t) (coulombK (S.x i t - S.x j t)) := by
            intro i; simp only [coulombForce, real_inner_smul_right, inner_sum]
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_sigma']
          refine Finset.sum_nbij (fun s => (s.1, s.2)) ?_ ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_sigma, S.mem_partners] at hs; exact S.mem_simPairs.mpr hs.2
          · intro s₁ _ s₂ _ h; rcases s₁ with ⟨i₁, j₁⟩; rcases s₂ with ⟨i₂, j₂⟩
            simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
          · intro p hp; refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, S.mem_partners]
            exact S.mem_simPairs.mp (Finset.mem_coe.mp hp)
          · intro s _; rfl
        rw [hsig]
        have hswap :
            ∑ p ∈ S.simPairs, inner ℝ (S.u p.1 t) (coulombK (S.x p.1 t - S.x p.2 t)) =
            -∑ p ∈ S.simPairs, inner ℝ (S.u p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp; exact S.mem_simPairs.mpr (S.sim_symm (S.mem_simPairs.mp hp))
          · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro p hp; exact ⟨(p.2, p.1), S.mem_simPairs.mpr (S.sim_symm (S.mem_simPairs.mp hp)), by simp⟩
          · intro p _
            dsimp only
            have : S.x p.2 t - S.x p.1 t = -(S.x p.1 t - S.x p.2 t) := by abel
            rw [this, coulombK_neg, inner_neg_right, neg_neg]
        have hsym :
            ∑ p ∈ S.simPairs, inner ℝ (S.u p.1 t - S.u p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) =
            2 * ∑ p ∈ S.simPairs, inner ℝ (S.u p.1 t) (coulombK (S.x p.1 t - S.x p.2 t)) := by
          simp_rw [inner_sub_left]
          rw [Finset.sum_sub_distrib]
          linarith
        rw [hsym]; ring
      rw [hwork]
      unfold potDeriv
      have hdiff : ∀ p : Fin k × Fin k,
          inner ℝ (S.u p.1 t - S.u p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) -
          inner ℝ (S.v p.1 t - S.v p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) =
          -inner ℝ (S.g p.1 t - S.g p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) := by
        intro p
        rw [S.hv_eq p.1 t htJ, S.hv_eq p.2 t htJ]
        have : (S.u p.1 t - S.u p.2 t) - ((S.u p.1 t + S.g p.1 t) - (S.u p.2 t + S.g p.2 t)) =
            -(S.g p.1 t - S.g p.2 t) := by abel
        rw [← inner_sub_left, this, inner_neg_left]
      calc (1 / 2 : ℝ) * S.N⁻¹ *
              ∑ p ∈ S.simPairs, inner ℝ (S.u p.1 t - S.u p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) +
            -(1 / 2 : ℝ) * S.N⁻¹ *
              ∑ p ∈ S.simPairs, inner ℝ (S.v p.1 t - S.v p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))
          = (1 / 2 : ℝ) * S.N⁻¹ *
              ∑ p ∈ S.simPairs,
                (inner ℝ (S.u p.1 t - S.u p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) -
                 inner ℝ (S.v p.1 t - S.v p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))) := by
              rw [Finset.sum_sub_distrib]; ring
        _ = (1 / 2 : ℝ) * S.N⁻¹ *
              ∑ p ∈ S.simPairs, -inner ℝ (S.g p.1 t - S.g p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) := by
              congr 1; exact Finset.sum_congr rfl fun p _ => hdiff p
        _ = -(1 / 2 : ℝ) * S.N⁻¹ *
              ∑ p ∈ S.simPairs, inner ℝ (S.g p.1 t - S.g p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) := by
              rw [Finset.sum_neg_distrib]; ring
    have hu_mean_le : ∀ i : Fin k, ‖S.u i t - S.uMean t‖ ≤ Y := by
      intro i
      have heq : S.u i t - S.uMean t = (k : ℝ)⁻¹ • ∑ j : Fin k, (S.u i t - S.u j t) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul]
        rfl
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
      calc (k : ℝ)⁻¹ * ‖∑ j : Fin k, (S.u i t - S.u j t)‖
          ≤ (k : ℝ)⁻¹ * ∑ j : Fin k, ‖S.u i t - S.u j t‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_pos.le)
        _ ≤ (k : ℝ)⁻¹ * ∑ _j : Fin k, Y :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hY i j t htJ) (inv_nonneg.mpr hk_pos.le)
        _ = Y := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ (ne_of_gt hk_pos)]
    let Fmean : R3 := (k : ℝ)⁻¹ • ∑ j : Fin k, S.F j t
    have hF_term : |∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.F i t)| ≤ (k : ℝ) * Y * f_max t := by
      have hdropF :
          ∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.F i t) =
          ∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.F i t - Fmean) := by
        simp_rw [inner_sub_right]
        rw [Finset.sum_sub_distrib, ← sum_inner, hsum_zero, inner_zero_left, sub_zero]
      rw [hdropF]
      have hFmean_le : ∀ i : Fin k, ‖S.F i t - Fmean‖ ≤ f_max t := by
        intro i
        have heq : S.F i t - Fmean = (k : ℝ)⁻¹ • ∑ j : Fin k, (S.F i t - S.F j t) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
        calc (k : ℝ)⁻¹ * ‖∑ j : Fin k, (S.F i t - S.F j t)‖
            ≤ (k : ℝ)⁻¹ * ∑ j : Fin k, ‖S.F i t - S.F j t‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_pos.le)
          _ ≤ (k : ℝ)⁻¹ * ∑ _j : Fin k, f_max t :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hf_bound i j t htJ) (inv_nonneg.mpr hk_pos.le)
          _ = f_max t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ (ne_of_gt hk_pos)]
      calc |∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.F i t - Fmean)|
          ≤ ∑ i : Fin k, |inner ℝ (S.u i t - S.uMean t) (S.F i t - Fmean)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, Y * f_max t := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc |inner ℝ (S.u i t - S.uMean t) (S.F i t - Fmean)|
                ≤ ‖S.u i t - S.uMean t‖ * ‖S.F i t - Fmean‖ := abs_real_inner_le_norm _ _
              _ ≤ Y * f_max t :=
                mul_le_mul (hu_mean_le i) (hFmean_le i) (norm_nonneg _) hY_nonneg
        _ = (k : ℝ) * Y * f_max t := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hB_term : |∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.B i t)| ≤
        (k : ℝ) * Y * ∑ i : Fin k, ‖S.B i t‖ := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have h1 : |∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.B i t)| ≤
          Y * ∑ i : Fin k, ‖S.B i t‖ := by
        rw [Finset.mul_sum]
        calc |∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.B i t)|
            ≤ ∑ i : Fin k, |inner ℝ (S.u i t - S.uMean t) (S.B i t)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin k, Y * ‖S.B i t‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              calc |inner ℝ (S.u i t - S.uMean t) (S.B i t)|
                  ≤ ‖S.u i t - S.uMean t‖ * ‖S.B i t‖ := abs_real_inner_le_norm _ _
                _ ≤ Y * ‖S.B i t‖ := mul_le_mul_of_nonneg_right (hu_mean_le i) (norm_nonneg _)
      have hB_nn : 0 ≤ Y * ∑ i : Fin k, ‖S.B i t‖ :=
        mul_nonneg hY_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)
      nlinarith
    have hg_term :
        |-(1 / 2 : ℝ) * S.N⁻¹ *
          ∑ p ∈ S.simPairs, inner ℝ (S.g p.1 t - S.g p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))| ≤
        2 * g_bound * (S.N⁻¹ * S.S_nu 2 t) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (inv_pos.mpr S.hN)]
      have hsum :
          |∑ p ∈ S.simPairs, inner ℝ (S.g p.1 t - S.g p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))| ≤
          2 * g_bound * ∑ p ∈ S.simPairs, (S.r p.1 p.2 t ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        calc |∑ p ∈ S.simPairs, inner ℝ (S.g p.1 t - S.g p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))|
            ≤ ∑ p ∈ S.simPairs, |inner ℝ (S.g p.1 t - S.g p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ S.simPairs, 2 * g_bound * (S.r p.1 p.2 t ^ 2)⁻¹ := by
              refine Finset.sum_le_sum fun p _ => ?_
              have hg2 : ‖S.g p.1 t - S.g p.2 t‖ ≤ 2 * g_bound := by
                calc ‖S.g p.1 t - S.g p.2 t‖
                    ≤ ‖S.g p.1 t‖ + ‖S.g p.2 t‖ := norm_sub_le _ _
                  _ ≤ g_bound + g_bound := add_le_add (hg p.1 t htJ) (hg p.2 t htJ)
                  _ = 2 * g_bound := by ring
              calc |inner ℝ (S.g p.1 t - S.g p.2 t) (coulombK (S.x p.1 t - S.x p.2 t))|
                  ≤ ‖S.g p.1 t - S.g p.2 t‖ * ‖coulombK (S.x p.1 t - S.x p.2 t)‖ :=
                    abs_real_inner_le_norm _ _
                _ = ‖S.g p.1 t - S.g p.2 t‖ * (S.r p.1 p.2 t ^ 2)⁻¹ := by rw [norm_coulombK]; rfl
                _ ≤ 2 * g_bound * (S.r p.1 p.2 t ^ 2)⁻¹ :=
                    mul_le_mul_of_nonneg_right hg2 (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2))
      have hcalc : 2 * g_bound * (S.N⁻¹ * S.S_nu 2 t) =
          (1 / 2 : ℝ) * S.N⁻¹ * (2 * g_bound * ∑ p ∈ S.simPairs, (S.r p.1 p.2 t ^ 2)⁻¹) := by
        unfold S_nu; ring
      rw [hcalc]
      have hN := S.hN
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    have hrearr :
        ((∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.coulombForce i t)) +
         (∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.F i t)) +
         (∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.B i t))) + S.potDeriv t =
        ((∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.coulombForce i t)) + S.potDeriv t) +
        (∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.F i t)) +
        (∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.B i t)) := by ring
    rw [hrearr, hcoul]
    have htri1 := abs_add_le
      (-(1 / 2 : ℝ) * S.N⁻¹ *
          ∑ p ∈ S.simPairs, inner ℝ (S.g p.1 t - S.g p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)) +
        ∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.F i t))
      (∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.B i t))
    have htri2 := abs_add_le
      (-(1 / 2 : ℝ) * S.N⁻¹ *
          ∑ p ∈ S.simPairs, inner ℝ (S.g p.1 t - S.g p.2 t) (coulombK (S.x p.1 t - S.x p.2 t)))
      (∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.F i t))
    linarith
  rw [hH_diff]
  have hB_norm_int_J : IntervalIntegrable (fun t => ∑ i : Fin k, ‖S.B i t‖) volume S.t₀ S.t₁ :=
    intervalIntegrable_finset_sum_real Finset.univ fun i _ => (S.hB_int i).norm
  have hrhs_int_J : IntervalIntegrable
      (fun t => (k : ℝ) * Y * (f_max t + ∑ i : Fin k, ‖S.B i t‖) +
        2 * g_bound * (S.N⁻¹ * S.S_nu 2 t)) volume S.t₀ S.t₁ :=
    ((hf_int.add hB_norm_int_J).const_mul ((k : ℝ) * Y)).add
      (((S.S_nu_intervalIntegrable 2).const_mul S.N⁻¹).const_mul (2 * g_bound))
  have hrhs_int_ab : IntervalIntegrable
      (fun t => (k : ℝ) * Y * (f_max t + ∑ i : Fin k, ‖S.B i t‖) +
        2 * g_bound * (S.N⁻¹ * S.S_nu 2 t)) volume a b :=
    hrhs_int_J.mono_set (by rw [uIcc_of_le hab, uIcc_of_le S.ht]; exact hsub)
  have h1 : |∫ t in a..b, ((∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t - uMeanDeriv t)) +
      S.potDeriv t)| ≤
      ∫ t in a..b, ((k : ℝ) * Y * (f_max t + ∑ i : Fin k, ‖S.B i t‖) +
        2 * g_bound * (S.N⁻¹ * S.S_nu 2 t)) := by
    calc |∫ t in a..b, ((∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t - uMeanDeriv t)) +
            S.potDeriv t)|
        ≤ ∫ t in a..b, |(∑ i : Fin k, inner ℝ (S.u i t - S.uMean t) (S.uDeriv i t - uMeanDeriv t)) +
            S.potDeriv t| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in a..b, ((k : ℝ) * Y * (f_max t + ∑ i : Fin k, ‖S.B i t‖) +
            2 * g_bound * (S.N⁻¹ * S.S_nu 2 t)) :=
          intervalIntegral.integral_mono_on hab
            ((intervalIntegrable_finset_sum_real Finset.univ fun i _ => hkin_int i).add hpot_int).abs
            hrhs_int_ab hpt_H
  have hrhs_nonneg : ∀ t ∈ S.J,
      0 ≤ (k : ℝ) * Y * (f_max t + ∑ i : Fin k, ‖S.B i t‖) +
        2 * g_bound * (S.N⁻¹ * S.S_nu 2 t) := by
    intro t ht
    have i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    have h0 : 0 ≤ f_max t := by simpa using hf_bound i0 i0 t ht
    have hB : 0 ≤ ∑ i : Fin k, ‖S.B i t‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hS2 : 0 ≤ S.S_nu 2 t := S.S_nu_nonneg 2 t
    have hN := S.hN
    positivity
  have h2 : ∫ t in a..b, ((k : ℝ) * Y * (f_max t + ∑ i : Fin k, ‖S.B i t‖) +
        2 * g_bound * (S.N⁻¹ * S.S_nu 2 t)) ≤
      ∫ t in S.t₀..S.t₁, ((k : ℝ) * Y * (f_max t + ∑ i : Fin k, ‖S.B i t‖) +
        2 * g_bound * (S.N⁻¹ * S.S_nu 2 t)) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le S.ht]
    exact setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le S.ht).mp hrhs_int_J)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hrhs_nonneg t (Ioc_subset_Icc_self ht))
      (Filter.Eventually.of_forall (Ioc_subset_Ioc ha.1 hb.2))
  have h3 : ∫ t in S.t₀..S.t₁, ((k : ℝ) * Y * (f_max t + ∑ i : Fin k, ‖S.B i t‖) +
        2 * g_bound * (S.N⁻¹ * S.S_nu 2 t)) =
      (k : ℝ) * Y * Φ + 2 * g_bound * S.A_val := by
    rw [intervalIntegral.integral_add
        ((hf_int.add hB_norm_int_J).const_mul ((k : ℝ) * Y))
        (((S.S_nu_intervalIntegrable 2).const_mul S.N⁻¹).const_mul (2 * g_bound)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  linarith

/-! ### Elementary inequalities for Steps 4 and 5 -/

/-- `‖u_i(t) - u_j(t)‖² ≤ 4 H(t)` for all `i, j` and `t`. -/
lemma norm_u_sub_sq_le_four_H (i j : Fin k) (t : ℝ) :
    ‖S.u i t - S.u j t‖ ^ 2 ≤ 4 * S.H_val t := by
  have hS1 : 0 ≤ S.N⁻¹ * S.S_nu 1 t := mul_nonneg (inv_nonneg.mpr S.hN.le) (S.S_nu_nonneg 1 t)
  by_cases hij : i = j
  · subst hij
    have hkin : 0 ≤ ∑ l : Fin k, ‖S.u l t - S.uMean t‖ ^ 2 :=
      Finset.sum_nonneg fun l _ => sq_nonneg _
    unfold H_val
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    linarith
  · have h1 : ‖S.u i t - S.u j t‖ ^ 2 ≤
        2 * (‖S.u i t - S.uMean t‖ ^ 2 + ‖S.u j t - S.uMean t‖ ^ 2) := by
      have htri : ‖S.u i t - S.u j t‖ ≤ ‖S.u i t - S.uMean t‖ + ‖S.u j t - S.uMean t‖ := by
        have : S.u i t - S.u j t = (S.u i t - S.uMean t) - (S.u j t - S.uMean t) := by abel
        rw [this]; exact norm_sub_le _ _
      nlinarith [sq_nonneg (‖S.u i t - S.uMean t‖ - ‖S.u j t - S.uMean t‖), norm_nonneg (S.u i t - S.u j t)]
    have h2 : ‖S.u i t - S.uMean t‖ ^ 2 + ‖S.u j t - S.uMean t‖ ^ 2 ≤
        ∑ l : Fin k, ‖S.u l t - S.uMean t‖ ^ 2 := by
      have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ =>
        sq_nonneg ‖S.u l t - S.uMean t‖
      rwa [Finset.sum_pair hij] at hle
    unfold H_val
    linarith

/-- Cauchy-Schwarz for Case 1: `(S_1(t))² ≤ k² S_2(t)`. -/
lemma S_nu_one_sq_le_S_nu_two (t : ℝ) :
    (S.S_nu 1 t) ^ 2 ≤ (k : ℝ) ^ 2 * S.S_nu 2 t := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := S.simPairs) (f := fun p => (S.r p.1 p.2 t)⁻¹)
  have hsq : ∑ p ∈ S.simPairs, ((S.r p.1 p.2 t)⁻¹) ^ 2 = ∑ p ∈ S.simPairs, (S.r p.1 p.2 t ^ 2)⁻¹ :=
    Finset.sum_congr rfl fun p _ => by rw [inv_pow]
  rw [hsq] at hcs
  have hcard := S.card_simPairs_le
  have hS2_nn : 0 ≤ ∑ p ∈ S.simPairs, (S.r p.1 p.2 t ^ 2)⁻¹ :=
    Finset.sum_nonneg fun p _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2)
  unfold S_nu
  simp only [pow_one]
  nlinarith

end GroupSystem
end Section1
end CoulombR3
